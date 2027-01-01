//! A subsearch in a condition of `search`: whether one of its rows holds of the row that is asked.
//!
//! What is proved ([`Lowering::nested`]): the predicate is true of a row exactly when one of the
//! first 10,000 rows of the subsearch has a column with a value, and each that has one is a field
//! of the row that equals it, as `field="value"` asks ([`one_row`]); and the same rows are asked
//! for every row. [`super::nested_said`] says that this is the meaning's `some_row`.
//! [`columns_read`] tells of which subsearches that is asked.
//!
//! That the plan of the subsearch gives rows of the subsearch is a premise here, for the theorem
//! of a whole search to supply. Left out of what is said, by name ([`asked_rows`]):
//! - a subsearch whose rows have lost their order, of which nobody can say which come first;
//! - a column with a list: of a list with a network and an address without a length, the
//!   address is asked as a network too;
//! - a value that is no text and that the module writes as no number.
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Scope, Table as Tuples, taken};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json::{self as formal, as_text};
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{World, table as gives_table, term};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::spelled::lemma_param;
#[cfg(verus_keep_ghost)]
use opentide_semantics::test::{compare, in_network};
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{contains, fold, starts};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value, listed, one};
use vstd::prelude::*;

use super::Lowering;
use super::columns::Columns;
#[cfg(verus_keep_ghost)]
use super::columns::texts_of;
#[cfg(verus_keep_ghost)]
use super::compared::{
    beside_text, glob_same, lemma_asked, lemma_compare_cidr, lemma_like_op, lemma_one_test,
    lemma_one_text, plainly as usually, says_when, scalar, seen, tested_as,
};
use super::compared::{glob, no_field};
use super::expression::is;
#[cfg(verus_keep_ghost)]
use super::expression::{asks, base_test};
#[cfg(verus_keep_ghost)]
use super::firsts::{counts, keeps, lemma_first_told, upto};
#[cfg(verus_keep_ghost)]
use super::flows::{
    as_told, asks_of, cols_of, flow_in, flowing, flows, is_row, lemma_a_flow,
    lemma_asked as lemma_place_asked, lemma_planned_flow, names, order_known, rows_in,
};
use super::headed::limited;
#[cfg(verus_keep_ghost)]
use super::held::Whole;
#[cfg(verus_keep_ghost)]
use super::meaning::stages::rows::internal;
#[cfg(verus_keep_ghost)]
use super::meaning::stages::{Flow, Searched, on_row};
#[cfg(verus_keep_ghost)]
use super::meaning::{Layout, On, terms};
use super::names::is_internal;
use super::plain::At;
use super::read::is_when;
use super::slashed::slashed;
#[cfg(verus_keep_ghost)]
use super::slashed::slashed_of;
use super::stages::MOST_OF_A_SUBSEARCH;
use super::table::Table;
#[cfg(verus_keep_ghost)]
use super::table::{Running, keys_of, runs_by};
use crate::form::{self, Choice, Json, Keys, Op, Predicate, Term, Value as _};
use crate::lookup::{above_zero, counting, zero};
#[cfg(verus_keep_ghost)]
use crate::made::{Reads as _, each_says, says, says_plan, says_term};
#[cfg(verus_keep_ghost)]
use crate::tested::{asking, lemma_made_so_tells};
#[cfg(verus_keep_ghost)]
use crate::told::arranged::lemma_order_has;
#[cfg(verus_keep_ghost)]
use crate::told::passing::{
    has_some, lemma_scalar_passes, lemma_some_pass, lemma_some_tells, once_each, passed_in,
    told_each,
};
#[cfg(verus_keep_ghost)]
use crate::told::plans::{Ground, Names, ground, has_most, has_plans, lemma_table_of};
#[cfg(verus_keep_ghost)]
use crate::told::{
    alike, gives, lemma_all_tells, lemma_any_tells, lemma_not_present_tells, lemma_present_tells,
    lemma_text_worth, tells, there, true_when, worth,
};
use crate::words::Case;
#[cfg(verus_keep_ghost)]
use crate::words::{As, MissingKey, Truth};
#[cfg(verus_keep_ghost)]
use opentide_mir::json;

// ---- Which subsearches are read
/// Whether a column gives its value as search text.
#[verus_spec(r => ensures r == terms::gives_text(name@))]
pub(super) fn gives_text(name: &str) -> bool {
    name == "search" || name == "query"
}

/// The columns of a subsearch that are asked of a row, where the search says all of them and each
/// is a field: those whose name does not begin with `_`.
#[verus_spec(r =>
    ensures
        r is Some <==> closed && forall|name: Text| #[trigger] columns.known().contains_key(name) ==> !terms::unread_column(name),
        r matches Some(all) ==> texts_of(all@).no_duplicates() && forall|name: Text| #[trigger]
            texts_of(all@).contains(name) <==> columns.known().contains_key(name) && !internal(name),
)]
pub(super) fn columns_read(closed: bool, columns: &Columns) -> Option<Vec<String>> {
    if !closed {
        return None;
    }
    let all = columns.names();
    let mut r: Vec<String> = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= all@.len(),
            texts_of(all@).no_duplicates(),
            forall|name: Text| #[trigger] texts_of(all@).contains(name) <==> columns.known().contains_key(name),
            forall|k: int| 0 <= k < i ==> !terms::unread_column(#[trigger] texts_of(all@)[k]),
            texts_of(r@).no_duplicates(),
            forall|name: Text| #[trigger] texts_of(r@).contains(name) <==> !internal(name) && exists|k: int|
                0 <= k < i && #[trigger] texts_of(all@)[k] == name,
        decreases all@.len() - i,
    ))]
    while i < all.len() {
        let name = all[i].as_str();
        proof! {
            assert(texts_of(all@)[i as int] == name@);
            assert(texts_of(all@).contains(name@));
        }
        if is_when(name) || gives_text(name) || no_field(name) {
            return None;
        }
        proof_decl! { let ghost before = r@; }
        if !is_internal(name) {
            r.push(name.to_owned());
            proof! {
                assert(texts_of(r@) =~= texts_of(before).push(name@));
                assert(!texts_of(before).contains(name@));
                assert forall|n: Text| #[trigger] texts_of(r@).contains(n) implies texts_of(before).contains(n) || n == name@ by {}
                assert(texts_of(r@)[texts_of(before).len() as int] == name@);
                assert forall|n: Text| texts_of(before).contains(n) implies #[trigger] texts_of(r@).contains(n) by {
                    let k = choose|k: int| 0 <= k < texts_of(before).len() && texts_of(before)[k] == n;
                    assert(texts_of(r@)[k] == n);
                }
            }
        }
        i += 1;
    }
    proof! {
        assert forall|name: Text| #[trigger] columns.known().contains_key(name) implies !terms::unread_column(name) by {
            assert(texts_of(all@).contains(name));
            let k = choose|k: int| 0 <= k < texts_of(all@).len() && texts_of(all@)[k] == name;
            assert(!terms::unread_column(texts_of(all@)[k]));
        }
    }
    proof! {
        assert forall|name: Text| #[trigger] texts_of(r@).contains(name) <==> columns.known().contains_key(name) && !internal(name) by {
            if columns.known().contains_key(name) && !internal(name) {
                assert(texts_of(all@).contains(name));
                let k = choose|k: int| 0 <= k < texts_of(all@).len() && texts_of(all@)[k] == name;
                assert(0 <= k < i && texts_of(all@)[k] == name);
            }
            if texts_of(r@).contains(name) {
                let k = choose|k: int| 0 <= k < i && #[trigger] texts_of(all@)[k] == name;
                assert(texts_of(all@).contains(name));
            }
        }
    }
    Some(r)
}

verus! {

// ---- What a row of the subsearch asks
/// Whether a column with `x` lets a row pass that has `u` in the field of its name: it has no
/// value, or one that the field equals, where `*` is a wildcard and a network holds its
/// addresses.
pub(in crate::spl) open spec fn meets(u: Value, x: Value) -> bool {
    x is Missing || {
        let t = as_text(x)->0;
        ||| like(u, t)
        ||| t.contains('/') && within(u, x)
    }
}

/// Whether one of the values is a text with wildcards.
pub(in crate::spl) open spec fn like(u: Value, t: Text) -> bool {
    exists|i: int| 0 <= i < listed(one(u)).len() && glob_same(#[trigger] listed(one(u))[i], t)
}

/// Whether one of the values is in a network.
pub(in crate::spl) open spec fn within(u: Value, x: Value) -> bool {
    exists|i: int|
        0 <= i < listed(one(u)).len() && in_network(#[trigger] listed(one(u))[i], x) is True
}

/// Whether something is said of a value of a column: it is one value, or none.
pub(in crate::spl) open spec fn single(x: Value) -> bool {
    scalar(x) || x is Missing
}

/// Whether a row of a subsearch holds of a row: one of its columns has a value, and the row has
/// each that has.
pub(in crate::spl) open spec fn row_meets(of: On, sub: On, all: Seq<Text>) -> bool {
    &&& exists|k: int| 0 <= k < all.len() && there(seen(sub, #[trigger] all[k]))
    &&& forall|k: int| 0 <= k < all.len() ==> meets(seen(of, #[trigger] all[k]), seen(sub, all[k]))
}

/// The rows of a subsearch that are asked.
pub(in crate::spl) open spec fn first_found(f: Flow) -> Flow {
    Flow { rows: upto(f.rows, 10_000), cols: f.cols }
}

/// Whether something is said of the rows of a subsearch: each column that is asked has one value
/// or none.
pub(in crate::spl) open spec fn asked_rows(s: Searched, f: Flow, all: Seq<Text>) -> bool {
    forall|i: int, k: int|
        #![trigger f.rows[i], all[k]]
        0 <= i < f.rows.len() && 0 <= k < all.len() ==> single(
            seen(on_row(s, f.cols, f.rows[i]), all[k]),
        )
}

/// Whether one of them holds of a row.
pub(in crate::spl) open spec fn one_row(of: On, s: Searched, f: Flow, all: Seq<Text>) -> bool {
    exists|i: int|
        0 <= i < f.rows.len() && row_meets(of, on_row(s, f.cols, #[trigger] f.rows[i]), all)
}

/// Whether `holds` is what each table says that the subsearch may give.
pub(in crate::spl) open spec fn settles(
    g: Ground,
    whole: Whole,
    b: Layout,
    all: Seq<Text>,
    of: On,
    may: spec_fn(Ground, Flow) -> bool,
    holds: bool,
) -> bool {
    forall|f: Flow| #[trigger]
        may(g, f) && f.cols == b && rows_in(g, whole, first_found(f)) ==> asked_rows(
            asks_of(g, whole),
            first_found(f),
            all,
        ) && one_row(of, asks_of(g, whole), first_found(f), all) == holds
}

/// The tables with those rows.
pub(in crate::spl) open spec fn first_from(
    b: Layout,
    may: spec_fn(Ground, Flow) -> bool,
) -> spec_fn(Ground, Flow) -> bool {
    |g: Ground, f: Flow|
        exists|sub: Flow| #[trigger] may(g, sub) && sub.cols == b && f == first_found(sub)
}

/// Whether a term is worth what a field has, on each row of a table.
pub(in crate::spl) open spec fn reads_field(
    me: Lowering,
    table: Table,
    name: Text,
    term: Term,
) -> bool {
    forall|on: On, w: World, at: Scope| #[trigger]
        me.fits(table, on, w, at) ==> worth(w, term, at, seen(on, name))
}

/// Whether a predicate asks a value of a column of the field that is passed in under `name`.
pub(in crate::spl) open spec fn asks_field(r: Predicate, name: Text, here: Term) -> bool {
    forall|w: World, at: Scope, u: Value, x: Value|
        #![trigger worth(w, here, at, x), at.params.contains_pair(name, u)]
        worth(w, here, at, x) && at.params.contains_pair(name, u) && single(x) ==> true_when(
            w,
            r,
            at,
            meets(u, x),
        )
}

/// Whether a predicate tells whether a term has a value.
pub(in crate::spl) open spec fn asks_there(r: Predicate, here: Term) -> bool {
    forall|w: World, at: Scope, x: Value| #[trigger]
        worth(w, here, at, x) ==> true_when(w, r, at, there(x))
}

// ---- One value
/// What is passed in under a name is worth it.
proof fn lemma_param_worth(w: World, of: Term, name: Text, at: Scope, u: Value)
    requires
        forall|x: means::Term| #[trigger]
            says_term(of.formal(), x) ==> x == means::Term::Param(name),
        at.params.contains_pair(name, u),
    ensures
        worth(w, of, at, u),
{
    assert forall|x: means::Term| #[trigger] says_term(of.formal(), x) implies gives(
        w,
        x,
        at,
        u,
    ) by {
        reveal(gives);
        assert forall|here: Scope| #[trigger] alike(here, at) implies (term(w, x, here) matches Ok(
            v,
        ) && v == u) by {
            lemma_param(w, name, here);
        }
    }
}

/// A test of two values is true or is not, whatever they are.
proof fn lemma_some_answer(
    w: World,
    at: Scope,
    j: formal::Json,
    of: Term,
    given: Term,
    op: Op,
    means_op: means::Op,
    case: Case,
    to: Option<As>,
    u: Value,
    b: Value,
) -> (holds: bool)
    requires
        tested_as(j, base_test(of.formal(), op, given.formal()), to, false),
        forall|o: means::Op| #[trigger] crate::made::op_says(op, o) ==> o == means_op,
        forall|c: means::Choice<Case>| #[trigger]
            crate::made::case_says(op, c) ==> c == means::Choice::Set(case),
        worth(w, of, at, u),
        worth(w, given, at, b),
    ensures
        says_when(w, j, at, holds),
{
    let base = base_test(of.formal(), op, given.formal());
    let values = super::expression::one_value(given.formal());
    let how = usually(to, false);
    let holds = crate::tested::passes(w.env, w.module.tokenizers, means_op, case, how, u, seq![b]);
    assert forall|p: means::Predicate| #[trigger] says(j, p) implies tells(w, p, at, holds) by {
        crate::made::lemma_test(base, j, of.formal(), op, values, Truth::False.formal(), p);
        Truth::False.lemma_reads();
        if let Some(to) = to {
            to.lemma_reads();
        }
        let t = p->Test_0;
        assert(values->List_0[0] == given.formal());
        assert(t.values.len() == 1 && says_term(given.formal(), t.values[0]));
        assert(crate::tested::made_so(p, of, op, seq![given], how));
        lemma_made_so_tells(w, p, of, op, seq![given], how, at, u, seq![b]);
    }
    holds
}

/// A text has a `/` where it contains the text of one.
proof fn lemma_has_slash(t: Text)
    ensures
        contains(t, seq!['/']) == t.contains('/'),
{
    if contains(t, seq!['/']) {
        let at = choose|at: int| 0 <= at <= t.len() && starts(#[trigger] t.skip(at), seq!['/']);
        assert(t.skip(at).take(1)[0] == '/');
        assert(t[at] == '/');
    }
    if t.contains('/') {
        let at = choose|at: int| 0 <= at < t.len() && t[at] == '/';
        assert(t.skip(at).take(1) =~= seq!['/']);
        assert(starts(t.skip(at), seq!['/']));
    }
}

/// What the test for a `/` says of one value.
proof fn lemma_slash_told(e: Env, own: Map<Text, Text>, x: Value)
    requires
        scalar(x),
    ensures
        (compare(
            e,
            own,
            asking(means::Op::Contains, Case::Exact, Some(As::Str)),
            x,
            Value::Str(seq!['/']),
        ) is True) == as_text(x)->0.contains('/'),
{
    lemma_one_text(x);
    let t = as_text(x)->0;
    lemma_has_slash(t);
    assert(one(Value::Str(seq!['/'])) == Value::Str(seq!['/']));
    assert(fold(Case::Exact, t) == t && fold(Case::Exact, seq!['/']) == seq!['/']);
    reveal(opentide_semantics::test::on_texts);
}

/// What each part says. Of no value the three say something, and it does not matter what.
#[verifier::spinoff_prover]
proof fn lemma_parts_say(
    w: World,
    at: Scope,
    pattern: Predicate,
    slash: Predicate,
    net: Predicate,
    here: Term,
    param: Term,
    safe: Term,
    stroke: Term,
    ops: (Op, Op, Op),
    u: Value,
    x: Value,
) -> (r: (bool, bool, bool))
    requires
        ops.0 matches Op::Glob(c, k) && c.formal() == Case::Ascii.formal() && k
            == crate::words::Wildcards::Star,
        ops.1 matches Op::Contains(c) && c.formal() == Case::Exact.formal(),
        ops.2 is Cidr,
        asks(pattern.formal(), param.formal(), ops.0, safe.formal()),
        asks(slash.formal(), here.formal(), ops.1, stroke.formal()),
        asks(net.formal(), param.formal(), ops.2, here.formal()),
        x is Missing || beside_text(w, pattern.formal(), at, u, as_text(x)->0),
        worth(w, here, at, x),
        worth(w, param, at, u),
        worth(w, safe, at, slashed_of(x)),
        worth(w, stroke, at, Value::Str(seq!['/'])),
        single(x),
    ensures
        says_when(w, pattern.formal(), at, r.0),
        says_when(w, slash.formal(), at, r.1),
        says_when(w, net.formal(), at, r.2),
        !(x is Missing) ==> r == (
            like(u, as_text(x)->0),
            as_text(x)->0.contains('/'),
            within(u, x),
        ),
{
    hide(says_when);
    let (e, own) = (w.env, w.module.tokenizers);
    lemma_asked(pattern.formal(), param.formal(), ops.0, safe.formal());
    lemma_asked(slash.formal(), here.formal(), ops.1, stroke.formal());
    lemma_asked(net.formal(), param.formal(), ops.2, here.formal());
    lemma_like_op(ops.0);
    Case::Exact.lemma_reads();
    let star = means::Op::Glob(means::Choice::Set(crate::words::Wildcards::Star));
    let b = Value::Str(seq!['/']);
    let to = Some(As::Str);
    let has = means::Op::Contains;
    if x is Missing {
        let y = slashed_of(x);
        let (a, c, d) = (pattern.formal(), slash.formal(), net.formal());
        let one_is = lemma_some_answer(w, at, a, param, safe, ops.0, star, Case::Ascii, to, u, y);
        let two_is = lemma_some_answer(w, at, c, here, stroke, ops.1, has, Case::Exact, to, x, b);
        let net_op = means::Op::Cidr;
        let three_is = lemma_some_answer(
            w,
            at,
            d,
            param,
            here,
            ops.2,
            net_op,
            Case::Exact,
            None,
            u,
            x,
        );
        (one_is, two_is, three_is)
    } else {
        lemma_slash_says(w, at, slash, here, stroke, ops.1, x);
        lemma_net_says(w, at, net, param, here, ops.2, u, x);
        assert(says_when(w, pattern.formal(), at, like(u, as_text(x)->0)));
        (like(u, as_text(x)->0), as_text(x)->0.contains('/'), within(u, x))
    }
}

/// Whether a value has a `/` in it.
proof fn lemma_slash_says(
    w: World,
    at: Scope,
    slash: Predicate,
    here: Term,
    stroke: Term,
    op: Op,
    x: Value,
)
    requires
        op matches Op::Contains(c) && c.formal() == Case::Exact.formal(),
        asks(slash.formal(), here.formal(), op, stroke.formal()),
        worth(w, here, at, x),
        worth(w, stroke, at, Value::Str(seq!['/'])),
        scalar(x),
    ensures
        says_when(w, slash.formal(), at, as_text(x)->0.contains('/')),
{
    hide(compare);
    lemma_asked(slash.formal(), here.formal(), op, stroke.formal());
    Case::Exact.lemma_reads();
    let (b, to, has) = (Value::Str(seq!['/']), Some(As::Str), means::Op::Contains);
    lemma_one_test(w, at, slash.formal(), here, stroke, op, has, Case::Exact, to, false, x, b);
    lemma_slash_told(w.env, w.module.tokenizers, x);
    lemma_one_text(x);
    assert(listed(one(x)) =~= seq![x]);
    assert(listed(one(x))[0] == x);
}

/// Whether the field holds an address of a network.
proof fn lemma_net_says(
    w: World,
    at: Scope,
    net: Predicate,
    param: Term,
    here: Term,
    op: Op,
    u: Value,
    x: Value,
)
    requires
        op is Cidr,
        asks(net.formal(), param.formal(), op, here.formal()),
        worth(w, here, at, x),
        worth(w, param, at, u),
        scalar(x),
    ensures
        says_when(w, net.formal(), at, within(u, x)),
{
    hide(compare);
    hide(in_network);
    let (e, own, all) = (w.env, w.module.tokenizers, listed(one(u)));
    lemma_asked(net.formal(), param.formal(), op, here.formal());
    let cidr = asking(means::Op::Cidr, Case::Exact, None);
    let net_op = means::Op::Cidr;
    lemma_one_test(w, at, net.formal(), param, here, op, net_op, Case::Exact, None, false, u, x);
    assert forall|i: int| 0 <= i < all.len() implies (compare(
        e,
        own,
        cidr,
        #[trigger] all[i],
        x,
    ) is True) == (in_network(all[i], x) is True) by {
        lemma_compare_cidr(e, own, all[i], x);
    }
    let some = exists|i: int|
        0 <= i < all.len() && compare(e, own, cidr, #[trigger] all[i], x) is True;
    if some {
        let i = choose|i: int|
            0 <= i < all.len() && compare(e, own, cidr, #[trigger] all[i], x) is True;
        assert(in_network(all[i], x) is True);
    }
    if within(u, x) {
        let i = choose|i: int| 0 <= i < all.len() && in_network(#[trigger] all[i], x) is True;
        assert(compare(e, own, cidr, all[i], x) is True);
    }
    assert(some == within(u, x));
}

/// The parts of a field, put together.
#[verifier::spinoff_prover]
proof fn lemma_hit(
    w: World,
    at: Scope,
    r: Predicate,
    parts: (Predicate, Predicate, Predicate),
    two: (Predicate, Predicate),
    here: Term,
    say: (bool, bool, bool),
    u: Value,
    x: Value,
)
    requires
        forall|p: means::Predicate| #[trigger]
            says(r.formal(), p) ==> (p matches means::Predicate::Any(ps) && each_says(
                seq![parts.0, parts.1, parts.2],
                ps,
            )),
        forall|p: means::Predicate| #[trigger]
            says(parts.2.formal(), p) ==> (p matches means::Predicate::All(ps) && each_says(
                seq![two.0, two.1],
                ps,
            )),
        forall|p: means::Predicate| #[trigger]
            says(parts.0.formal(), p) ==> (p matches means::Predicate::Not(q) && (
            *q matches means::Predicate::Present(y, empty) && says_term(here.formal(), y) && empty
                == means::Choice::Set(false))),
        worth(w, here, at, x),
        says_when(w, parts.1.formal(), at, say.0),
        says_when(w, two.0.formal(), at, say.1),
        says_when(w, two.1.formal(), at, say.2),
        single(x),
        !(x is Missing) ==> say == (
            like(u, as_text(x)->0),
            as_text(x)->0.contains('/'),
            within(u, x),
        ),
    ensures
        true_when(w, r, at, meets(u, x)),
{
    hide(like);
    hide(within);
    let both = say.1 && say.2;
    assert forall|p: means::Predicate| #[trigger] says(parts.2.formal(), p) implies tells(
        w,
        p,
        at,
        both,
    ) by {
        let ps = p->All_0;
        let (of, hold) = (seq![two.0, two.1], seq![say.1, say.2]);
        assert(of[0] == two.0 && of[1] == two.1);
        assert(says(of[0].formal(), ps[0]) && says(of[1].formal(), ps[1]));
        assert(tells(w, ps[0], at, hold[0]) && tells(w, ps[1], at, hold[1]));
        lemma_all_tells(w, ps, at, hold);
        assert((forall|i: int| 0 <= i < hold.len() ==> hold[i]) == both) by {
            assert(hold[0] == say.1 && hold[1] == say.2);
        }
    }
    assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(
        w,
        p,
        at,
        meets(u, x),
    ) by {
        let ps = p->Any_0;
        let of = seq![parts.0, parts.1, parts.2];
        let hold = seq![!there(x), say.0, both];
        assert(of[0] == parts.0 && of[1] == parts.1 && of[2] == parts.2);
        assert(says(of[0].formal(), ps[0]) && says(of[1].formal(), ps[1]) && says(
            of[2].formal(),
            ps[2],
        ));
        assert(tells(w, ps[0], at, hold[0])) by {
            let y = *ps[0]->Not_0;
            lemma_not_present_tells(w, y->Present_0, at, x);
        }
        assert(tells(w, ps[1], at, hold[1]));
        assert(tells(w, ps[2], at, hold[2]));
        lemma_any_tells(w, ps, at, hold);
        assert((exists|i: int| 0 <= i < hold.len() && hold[i]) == meets(u, x)) by {
            assert(hold[0] == !there(x) && hold[1] == say.0 && hold[2] == both);
        }
    }
}

} // verus!

/// Whether the field that is passed in under `name` has the value of a column, where it has one.
/// The value is written into the search in quotes, where a `*` is still a wildcard and an address
/// with a length still a network.
#[verus_spec(r => ensures asks_field(r, name@, here))]
fn hit(name: &str, here: Term) -> Predicate {
    let (first, second, third) = (here.again(), here.again(), here.again());
    proof_decl! { let ghost (a, b, c) = (first, second, third); }
    let none = Predicate::not(Predicate::present(first));
    let value = Term::param(name);
    let again = value.again();
    proof_decl! { let ghost (v0, v1) = (value, again); }
    let safe = slashed(second);
    proof_decl! { let ghost safe_is = safe; }
    let pattern = glob(value, safe);
    let (contains, stroke) = (Op::Contains(Choice::of(Case::Exact)), Term::text("/"));
    proof_decl! { let ghost (o1, stroke_is) = (contains, stroke); }
    let slash = is(third, contains, stroke);
    let net = is(again, Op::Cidr, here);
    let both = vec![slash, net];
    proof_decl! { let ghost (two, slash_is, net_is) = (both@, slash, net); }
    let inside = Predicate::all(both);
    let parts = vec![none, pattern, inside];
    proof_decl! { let ghost three = parts@; }
    let r = Predicate::some_of(parts);
    proof! {
        assert(two =~= seq![slash_is, net_is]);
        assert(three =~= seq![none, pattern, inside]);
        reveal_strlit("/");
        assert("/"@ =~= seq!['/']);
        let o0 = choose|o: Op| (o matches Op::Glob(c, k) && c.formal() == Case::Ascii.formal() && k
            == crate::words::Wildcards::Star) && #[trigger] asks(pattern.formal(), v0.formal(), o, safe_is.formal());
        assert forall|w: World, at: Scope, u: Value, x: Value|
            #![trigger worth(w, here, at, x), at.params.contains_pair(name@, u)]
            worth(w, here, at, x) && at.params.contains_pair(name@, u) && single(x) implies true_when(w, r, at, meets(u, x)) by {
            lemma_param_worth(w, v0, name@, at, u);
            lemma_param_worth(w, v1, name@, at, u);
            lemma_text_worth(w, stroke_is, at, "/"@);
            assert(worth(w, a, at, x) && worth(w, b, at, x) && worth(w, c, at, x));
            assert(worth(w, safe_is, at, slashed_of(x)));
            assert(asks(net_is.formal(), v0.formal(), Op::Cidr, here.formal())) by {
                assert(v0.formal() == v1.formal());
            }
            let ops = (o0, o1, Op::Cidr);
            let say = lemma_parts_say(w, at, pattern, slash_is, net_is, here, v0, safe_is, stroke_is, ops, u, x);
            lemma_hit(w, at, r, (none, pattern, inside), (slash_is, net_is), a, say, u, x);
        }
    }
    r
}

impl Lowering<'_> {
    /// What a search compares of a field: a time is its seconds.
    #[verus_spec(r => ensures reads_field(*self, *table, name@, r))]
    fn field_read(&self, name: &str, table: &Table) -> Term {
        let of = self.field(name, table);
        proof_decl! { let ghost read = of.term; }
        let r = of.plain();
        proof! {
            assert forall|on: On, w: World, at: Scope| #[trigger] self.fits(*table, on, w, at) implies
                worth(w, r, at, seen(on, name@)) by {
                assert(worth(w, read, at, super::meaning::field(on, name@)));
            }
        }
        r
    }

    /// The test of a row of the subsearch, and the fields that are passed in under the names.
    #[verus_spec(r =>
        ensures
            r.1@.len() == all@.len(),
            forall|k: int| 0 <= k < all@.len() ==> reads_field(*self, *table, all@[k]@, #[trigger] r.1@[k]),
            asks_rows(*self, *inner, texts_of(all@), r.0),
    )]
    fn row_test(&self, all: &[String], inner: &Table, table: &Table) -> (Predicate, Vec<Term>) {
        let mut some: Vec<Predicate> = Vec::new();
        let mut hits: Vec<Predicate> = Vec::new();
        let mut given: Vec<Term> = Vec::new();
        proof_decl! { let ghost mut heres: Seq<Term> = Seq::empty(); }
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= all@.len(),
                some@.len() == i && hits@.len() == i && given@.len() == i && heres.len() == i,
                forall|k: int| 0 <= k < i ==> reads_field(*self, *table, all@[k]@, #[trigger] given@[k]),
                forall|k: int| 0 <= k < i ==> reads_field(*self, *inner, all@[k]@, #[trigger] heres[k]),
                forall|k: int| 0 <= k < i ==> asks_there(#[trigger] some@[k], heres[k]),
                forall|k: int| 0 <= k < i ==> asks_field(#[trigger] hits@[k], all@[k]@, heres[k]),
            decreases all@.len() - i,
        ))]
        while i < all.len() {
            let name = all[i].as_str();
            given.push(self.field_read(name, table));
            let here = self.field_read(name, inner);
            let copy = here.again();
            proof_decl! { let ghost (kept, again) = (here, copy); }
            let value = Predicate::present(copy);
            proof! {
                heres = heres.push(kept);
                assert(asks_there(value, kept)) by {
                    assert forall|w: World, at: Scope, x: Value| #[trigger] worth(w, kept, at, x) implies true_when(w, value, at, there(x)) by {
                        assert forall|p: means::Predicate| #[trigger] says(value.formal(), p) implies tells(w, p, at, there(x)) by {
                            lemma_present_tells(w, p->Present_0, at, x);
                        }
                    }
                }
            }
            some.push(value);
            hits.push(hit(name, here));
            i += 1;
        }
        proof_decl! { let ghost (theres, asked) = (some@, hits@); }
        let first = Predicate::some_of(some);
        let mut parts = vec![first];
        parts.append(&mut hits);
        proof! { assert(parts@ =~= seq![first] + asked); }
        let r = Predicate::all(parts);
        proof! {
            lemma_row_test(*self, *inner, texts_of(all@), r, first, theres, asked, heres);
        }
        (r, given)
    }

    /// The first rows of a subsearch.
    #[verus_spec(r =>
        ensures
            cols_of(r) == cols_of(inner) && r.order == inner.order,
            forall|may: spec_fn(Ground, Flow) -> bool| #[trigger] flows(*self, inner, may) && inner.order is By
                ==> flows(*self, r, first_from(cols_of(inner), may)),
    )]
    fn first_rows(&self, inner: Table) -> Table {
        let order = inner.running(self.session.profile());
        let most = limited(MOST_OF_A_SUBSEARCH, false);
        proof_decl! { let ghost (from, by, n) = (inner, order.formal(), most.formal()); }
        let r = Table {
            plan: inner.plan.keep(most, Keys::None, order),
            ..inner
        };
        proof! {
            let none = Seq::<formal::Json>::empty();
            let run = keys_of(from.order);
            assert(crate::made::each(Seq::<Term>::empty()) == formal::Json::List(none)) by {
                assert(crate::made::each(Seq::<Term>::empty())->List_0 =~= none);
            }
            assert forall|may: spec_fn(Ground, Flow) -> bool| #[trigger] flows(*self, from, may) && from.order is By
                implies flows(*self, r, first_from(cols_of(from), may)) by {
                assert(keeps(r.plan.formal(), from.plan.formal(), 10_000, none, MissingKey::Drop, run)) by {
                    let start = seq![("input"@, from.plan.formal()), ("n"@, n), ("per"@, formal::Json::List(none))];
                    assert(start + Seq::<(Text, formal::Json)>::empty() =~= start);
                    assert(counts(n, 10_000) && runs_by(by, run));
                }
                lemma_first(*self, from, r, may);
            }
        }
        r
    }

    /// Whether one of the first rows of a subsearch holds of a row.
    #[verus_spec(r =>
        requires
            texts_of(all@).no_duplicates(),
        ensures
            asks_rows_of(*old(self), *final(self), inner, *table, texts_of(all@), r),
    )]
    pub(super) fn nested(
        &mut self,
        inner: Table,
        all: &[String],
        name: &str,
        table: &Table,
        at: &At,
    ) -> Predicate {
        proof_decl! { let ghost (was, from) = (*self, inner); }
        let (test, fields) = self.row_test(all, &inner, table);
        proof_decl! { let ghost (asked, passed) = (test, fields@); }
        let first = self.first_rows(inner);
        proof_decl! { let ghost mid = first; }
        let rows = self.session.plan(name, first.plan, true);
        proof_decl! { let ghost named = rows; }
        let kept = rows.filter(test);
        proof_decl! { let ghost left = kept; }
        let count = counting(&self.session, kept, at.span);
        proof_decl! { let ghost counted = count; }
        let given = passed_to(all, fields);
        proof_decl! { let ghost told = json(given); }
        let members = vec![
            ("scalar", count.json()),
            ("column", form::text("n")),
            ("params", given),
        ];
        proof_decl! { let ghost parts = members@; }
        let found = Term::from_json(form::object(members));
        proof_decl! { let ghost scalar_is = found; }
        let none = zero();
        proof_decl! { let ghost none_is = none; }
        let r = above_zero(&self.session, found, none, at.span);
        proof! {
            let scalar = seq![
                ("scalar"@, counted.formal()),
                ("column"@, formal::Json::Str("n"@)),
                ("params"@, told),
            ];
            assert(crate::made::written(parts) =~= scalar);
            assert(scalar_is.formal() == formal::Json::Object(scalar));
            let to = Table { plan: named, ..mid };
            assert forall|may: spec_fn(Ground, Flow) -> bool| #[trigger] flows(was, from, may) && from.order is By
                implies answers(was, *self, from, *table, texts_of(all@), r, may) by {
                let few = first_from(cols_of(from), may);
                lemma_planned_flow(was, mid, *self, to, name@, few);
                lemma_nested(was, *self, from, *table, to, texts_of(all@), asked, passed, left, counted, told,
                    scalar_is, none_is, r, may);
            }
        }
        r
    }
}

/// The fields of a row that the plan of a `scalar` is told, each under its name.
#[verus_spec(r =>
    requires
        fields@.len() == all@.len(),
    ensures
        passed_in(json(r), texts_of(all@), Seq::new(fields@.len(), |k: int| fields@[k].formal())),
)]
fn passed_to(all: &[String], fields: Vec<Term>) -> Json {
    let mut r: Vec<Json> = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= all@.len() && fields@.len() == all@.len(),
            r@.len() == i,
            forall|k: int| 0 <= k < i ==> #[trigger] json(r@[k]) == formal::Json::List(
                seq![formal::Json::Str(all@[k]@), fields@[k].formal()]),
        decreases all@.len() - i,
    ))]
    while i < all.len() {
        let two = vec![form::text(&all[i]), fields[i].again().json()];
        proof_decl! { let ghost pair = two@; }
        r.push(form::list(two));
        proof! {
            assert(crate::made::listed(pair)->List_0 =~= seq![formal::Json::Str(all@[i as int]@), fields@[i as int].formal()]);
        }
        i += 1;
    }
    let made = form::list(r);
    proof! {
        let items = json(made)->List_0;
        assert forall|k: int| 0 <= k < items.len() implies #[trigger] items[k] == formal::Json::List(
            seq![formal::Json::Str(texts_of(all@)[k]), Seq::new(fields@.len(), |k: int| fields@[k].formal())[k]]) by {
            assert(items[k] == json(r@[k]));
        }
    }
    made
}

verus! {

/// Whether a predicate is true of a row exactly when one of the first rows that a subsearch may
/// give holds of it.
pub(in crate::spl) open spec fn answers(
    was: Lowering,
    me: Lowering,
    from: Table,
    table: Table,
    all: Seq<Text>,
    r: Predicate,
    may: spec_fn(Ground, Flow) -> bool,
) -> bool {
    forall|on: On, w: World, at: Scope, holds: bool|
        #![trigger was.fits(table, on, w, at), true_when(w, r, at, holds)]
        has_plans(w, names(me)) && was.elements() == Map::<Text, Text>::empty() && was.fits(
            table,
            on,
            w,
            at,
        ) && settles(ground(w), was.whole(), cols_of(from), all, on, may, holds) ==> true_when(
            w,
            r,
            at,
            holds,
        )
}

/// The same, of each account of the subsearch that its plan keeps to.
pub(in crate::spl) open spec fn asks_rows_of(
    was: Lowering,
    me: Lowering,
    from: Table,
    table: Table,
    all: Seq<Text>,
    r: Predicate,
) -> bool {
    forall|may: spec_fn(Ground, Flow) -> bool| #[trigger]
        flows(was, from, may) && from.order is By ==> answers(was, me, from, table, all, r, may)
}

/// Whether a predicate tells of a row of the subsearch whether it holds of the row whose fields
/// are passed in.
pub(in crate::spl) open spec fn asks_rows(
    me: Lowering,
    inner: Table,
    all: Seq<Text>,
    test: Predicate,
) -> bool {
    forall|sub: On, of: On, w: World, at: Scope|
        #![trigger me.fits(inner, sub, w, at), row_meets(of, sub, all)]
        me.fits(inner, sub, w, at) && told_each(at, fields_of(of, all)) && (forall|k: int|
            0 <= k < all.len() ==> single(seen(sub, #[trigger] all[k]))) ==> true_when(
            w,
            test,
            at,
            row_meets(of, sub, all),
        )
}

/// The fields that are passed in, each with its value.
pub(in crate::spl) open spec fn fields_of(of: On, all: Seq<Text>) -> Seq<(Text, Value)> {
    all.map_values(|name: Text| (name, seen(of, name)))
}

/// The tests of the fields, put together.
#[verifier::spinoff_prover]
proof fn lemma_row_test(
    me: Lowering,
    inner: Table,
    all: Seq<Text>,
    r: Predicate,
    first: Predicate,
    theres: Seq<Predicate>,
    asked: Seq<Predicate>,
    heres: Seq<Term>,
)
    requires
        theres.len() == all.len() && asked.len() == all.len() && heres.len() == all.len(),
        forall|k: int| 0 <= k < all.len() ==> reads_field(me, inner, all[k], #[trigger] heres[k]),
        forall|k: int| 0 <= k < all.len() ==> asks_there(#[trigger] theres[k], heres[k]),
        forall|k: int| 0 <= k < all.len() ==> asks_field(#[trigger] asked[k], all[k], heres[k]),
        forall|p: means::Predicate| #[trigger]
            says(first.formal(), p) ==> (p matches means::Predicate::Any(ps) && each_says(
                theres,
                ps,
            )),
        forall|p: means::Predicate| #[trigger]
            says(r.formal(), p) ==> (p matches means::Predicate::All(ps) && each_says(
                seq![first] + asked,
                ps,
            )),
    ensures
        asks_rows(me, inner, all, r),
{
    hide(meets);
    hide(single);
    assert forall|sub: On, of: On, w: World, at: Scope|
        #![trigger me.fits(inner, sub, w, at), row_meets(of, sub, all)]
        me.fits(inner, sub, w, at) && told_each(at, fields_of(of, all)) && (forall|k: int|
            0 <= k < all.len() ==> single(seen(sub, #[trigger] all[k]))) implies true_when(
        w,
        r,
        at,
        row_meets(of, sub, all),
    ) by {
        let has = Seq::new(all.len(), |k: int| there(seen(sub, all[k])));
        let fit = Seq::new(all.len(), |k: int| meets(seen(of, all[k]), seen(sub, all[k])));
        let some = exists|k: int| 0 <= k < has.len() && has[k];
        assert forall|k: int| 0 <= k < all.len() implies worth(
            w,
            #[trigger] heres[k],
            at,
            seen(sub, all[k]),
        ) by {
            assert(reads_field(me, inner, all[k], heres[k]));
        }
        assert forall|p: means::Predicate| #[trigger] says(first.formal(), p) implies tells(
            w,
            p,
            at,
            some,
        ) by {
            let ps = p->Any_0;
            assert forall|k: int| 0 <= k < ps.len() implies tells(
                w,
                #[trigger] ps[k],
                at,
                has[k],
            ) by {
                assert(says(theres[k].formal(), ps[k]));
                assert(worth(w, heres[k], at, seen(sub, all[k])));
                assert(true_when(w, theres[k], at, has[k]));
            }
            lemma_any_tells(w, ps, at, has);
        }
        assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(
            w,
            p,
            at,
            row_meets(of, sub, all),
        ) by {
            let ps = p->All_0;
            let parts = seq![first] + asked;
            let hold = seq![some] + fit;
            assert forall|i: int| 0 <= i < ps.len() implies tells(
                w,
                #[trigger] ps[i],
                at,
                hold[i],
            ) by {
                assert(says(parts[i].formal(), ps[i]));
                if i == 0 {
                    assert(parts[0] == first);
                } else {
                    let k = i - 1;
                    let given = fields_of(of, all);
                    assert(parts[i] == asked[k]);
                    assert(given[k] == (all[k], seen(of, all[k])));
                    assert(at.params.contains_pair(given[k].0, given[k].1));
                    assert(worth(w, heres[k], at, seen(sub, all[k])));
                    assert(single(seen(sub, all[k])));
                    assert(asks_field(asked[k], all[k], heres[k]));
                    assert(true_when(w, asked[k], at, fit[k]));
                }
            }
            lemma_all_tells(w, ps, at, hold);
            let every = forall|i: int| 0 <= i < hold.len() ==> hold[i];
            assert(every == row_meets(of, sub, all)) by {
                if every {
                    assert(hold[0] == some);
                    let k = choose|k: int| 0 <= k < has.len() && has[k];
                    assert(there(seen(sub, all[k])));
                    assert forall|k: int| 0 <= k < all.len() implies meets(
                        seen(of, #[trigger] all[k]),
                        seen(sub, all[k]),
                    ) by {
                        assert(hold[k + 1] == fit[k]);
                    }
                }
                if row_meets(of, sub, all) {
                    let k = choose|k: int|
                        0 <= k < all.len() && there(seen(sub, #[trigger] all[k]));
                    assert(has[k]);
                    assert forall|i: int| 0 <= i < hold.len() implies hold[i] by {
                        if i > 0 {
                            assert(meets(seen(of, all[i - 1]), seen(sub, all[i - 1])));
                            assert(hold[i] == fit[i - 1]);
                        }
                    }
                }
            }
        }
    }
}

/// The plan gives the first rows.
#[verifier::spinoff_prover]
proof fn lemma_first(me: Lowering, from: Table, to: Table, may: spec_fn(Ground, Flow) -> bool)
    requires
        flows(me, from, may),
        from.order is By,
        to.order == from.order && cols_of(to) == cols_of(from),
        keeps(
            to.plan.formal(),
            from.plan.formal(),
            10_000,
            Seq::empty(),
            MissingKey::Drop,
            keys_of(from.order),
        ),
    ensures
        flows(me, to, first_from(cols_of(from), may)),
{
    hide(is_row);
    reveal(flows);
    let (whole, cols, all) = (me.whole(), cols_of(from), names(me));
    let more = first_from(cols, may);
    let values = choose|values: spec_fn(Ground, Record) -> Seq<Value>| #[trigger]
        order_known(all, from.order, values) && crate::told::plans::table_of(
            from.plan.formal(),
            all,
            as_told(whole, cols, from.order, values, may),
        );
    assert forall|g: Ground, f: Flow| #[trigger] may(g, f) && f.cols == cols implies more(
        g,
        Flow { rows: upto(f.rows, 10_000), cols },
    ) by {
        assert(first_found(f) == Flow { rows: upto(f.rows, 10_000), cols });
    }
    lemma_first_told(
        all,
        whole,
        cols,
        from.plan.formal(),
        to.plan.formal(),
        10_000,
        MissingKey::Drop,
        from.order,
        values,
        may,
        more,
    );
}

/// Whether a row is one of a flow.
spec fn has_row(f: Flow, row: Record) -> bool {
    exists|k: int| 0 <= k < f.rows.len() && #[trigger] f.rows[k] == row
}

/// Whether a row is one of a table.
spec fn is_of(rows: Tuples, row: Record) -> bool {
    exists|i: int| 0 <= i < rows.len() && (#[trigger] rows[i]).row == row
}

/// Whether a flow has the rows of a table, in some order.
spec fn same_rows(f: Flow, rows: Tuples) -> bool {
    &&& forall|i: int| 0 <= i < rows.len() ==> has_row(f, (#[trigger] rows[i]).row)
    &&& forall|k: int| 0 <= k < f.rows.len() ==> is_of(rows, #[trigger] f.rows[k])
}

/// What the plan gives are the rows of a table that the subsearch may give, each a row of the
/// layout.
#[verifier::spinoff_prover]
proof fn lemma_found_rows(
    me: Lowering,
    to: Table,
    input: means::Plan,
    cols: Layout,
    may: spec_fn(Ground, Flow) -> bool,
    w: World,
    at: Scope,
) -> (f: Flow)
    requires
        flows(me, to, first_from(cols, may)),
        cols_of(to) == cols,
        has_plans(w, names(me)),
        says_plan(to.plan.formal(), input),
    ensures
        gives_table(w, input, at) matches Ok(rows) && same_rows(f, rows),
        first_from(cols, may)(ground(w), f),
        f.cols == cols,
        rows_in(ground(w), me.whole(), f),
{
    hide(is_row);
    reveal(flows);
    let (whole, known) = (me.whole(), names(me));
    let few = first_from(cols, may);
    let values = choose|values: spec_fn(Ground, Record) -> Seq<Value>| #[trigger]
        order_known(known, to.order, values) && crate::told::plans::table_of(
            to.plan.formal(),
            known,
            as_told(whole, cols, to.order, values, few),
        );
    let told = as_told(whole, cols, to.order, values, few);
    let g = ground(w);
    lemma_table_of(w, to.plan.formal(), input, at, known, told);
    let rows = gives_table(w, input, at)->Ok_0;
    let found = lemma_a_flow(g, whole, cols, to.order, values, few, rows);
    let f = flow_in(cols, rows, found);
    assert forall|k: int| 0 <= k < f.rows.len() implies 0 <= found[k] < rows.len()
        && #[trigger] f.rows[k] == rows[found[k]].row by {}
    assert forall|i: int| 0 <= i < rows.len() implies has_row(f, (#[trigger] rows[i]).row) by {
        lemma_order_has(found, rows.len(), i);
        let k = choose|k: int| 0 <= k < found.len() && found[k] == i;
        assert(f.rows[k] == rows[i].row);
    }
    assert forall|k: int| 0 <= k < f.rows.len() implies is_row(
        g,
        whole,
        cols,
        #[trigger] f.rows[k],
    ) by {
        assert(is_row(g, whole, cols, rows[found[k]].row));
    }
    assert(gives_table(w, input, at) is Ok);
    assert forall|k: int| 0 <= k < f.rows.len() implies is_of(rows, #[trigger] f.rows[k]) by {
        let i = found[k];
        assert(0 <= i < rows.len() && f.rows[k] == rows[i].row);
    }
    assert(same_rows(f, rows));
    f
}

/// The test of the filter tells whether a row holds.
proof fn lemma_told_row(
    was: Lowering,
    me: Lowering,
    from: Table,
    all: Seq<Text>,
    test: Predicate,
    condition: means::Predicate,
    on: On,
    w: World,
    here: Scope,
)
    requires
        was.whole() == me.whole(),
        was.elements() == me.elements(),
        me.elements() == Map::<Text, Text>::empty(),
        has_plans(w, names(me)),
        has_most(names(me), names(was)),
        says(test.formal(), condition),
        asks_rows(was, from, all, test),
        is_row(ground(w), me.whole(), cols_of(from), here.row),
        told_each(here, fields_of(on, all)),
        forall|n: int|
            0 <= n < all.len() ==> single(
                seen(
                    on_row(asks_of(ground(w), me.whole()), cols_of(from), here.row),
                    #[trigger] all[n],
                ),
            ),
    ensures
        tells(
            w,
            condition,
            here,
            row_meets(on, on_row(asks_of(ground(w), me.whole()), cols_of(from), here.row), all),
        ),
{
    hide(is_row);
    hide(row_meets);
    let sub = on_row(asks_of(ground(w), me.whole()), cols_of(from), here.row);
    lemma_less_plans(names(me), names(was), w);
    lemma_place_asked(was, from, w, here);
    assert(was.fits(from, sub, w, here));
    assert(true_when(w, test, here, row_meets(on, sub, all)));
}

/// What a module is told of more names it is told of fewer.
proof fn lemma_less_plans(more: Names, of: Names, w: World)
    requires
        has_most(more, of),
        has_plans(w, more),
    ensures
        has_plans(w, of),
{
    assert forall|i: int| 0 <= i < of.plans.len() implies {
        let one = #[trigger] of.plans[i];
        w.module.plans.contains_key(one.0) && says_plan(one.1, w.module.plans[one.0])
    } by {
        assert(of.plans[i] == more.plans[i]);
    }
}

/// The filter of the first rows has a row exactly when one of them holds.
#[verifier::spinoff_prover]
proof fn lemma_has_some(
    was: Lowering,
    me: Lowering,
    from: Table,
    to: Table,
    all: Seq<Text>,
    test: Predicate,
    left: means::Plan,
    may: spec_fn(Ground, Flow) -> bool,
    on: On,
    w: World,
    holds: bool,
)
    requires
        was.whole() == me.whole(),
        was.elements() == me.elements(),
        me.elements() == Map::<Text, Text>::empty(),
        flows(me, to, first_from(cols_of(from), may)),
        cols_of(to) == cols_of(from),
        has_plans(w, names(me)),
        has_most(names(me), names(was)),
        left matches means::Plan::Filter { input, condition } && says_plan(to.plan.formal(), *input)
            && says(test.formal(), condition),
        asks_rows(was, from, all, test),
        settles(ground(w), was.whole(), cols_of(from), all, on, may, holds),
    ensures
        has_some(w, left, fields_of(on, all), holds),
{
    hide(is_row);
    hide(row_meets);
    hide(asks_rows);
    hide(single);
    hide(told_each);
    hide(has_plans);
    hide(has_most);
    let (whole, cols) = (me.whole(), cols_of(from));
    let (input, condition) = (*left->Filter_input, left->Filter_condition);
    let given = fields_of(on, all);
    let s = asks_of(ground(w), whole);
    let passes = |row: Record| row_meets(on, on_row(s, cols, row), all);
    assert forall|at: Scope| #[trigger] told_each(at, given) implies (gives_table(
        w,
        left,
        at,
    ) matches Ok(rows) && (rows.len() > 0) == holds) by {
        let f = lemma_found_rows(me, to, input, cols, may, w, at.part(0));
        let rows = gives_table(w, input, at.part(0))->Ok_0;
        let sub = choose|sub: Flow| #[trigger]
            may(ground(w), sub) && sub.cols == cols && f == first_found(sub);
        assert(asked_rows(s, f, all) && one_row(on, s, f, all) == holds);
        assert forall|here: Scope, i: int|
            #![trigger tells(w, condition, here, passes(rows[i].row))]
            0 <= i < rows.len() && here.row == rows[i].row && told_each(here, given) implies tells(
            w,
            condition,
            here,
            passes(rows[i].row),
        ) by {
            assert(has_row(f, rows[i].row));
            let k = choose|k: int| 0 <= k < f.rows.len() && #[trigger] f.rows[k] == rows[i].row;
            assert(is_row(ground(w), whole, cols, f.rows[k]));
            assert forall|n: int| 0 <= n < all.len() implies single(
                seen(on_row(s, cols, here.row), #[trigger] all[n]),
            ) by {
                assert(f.rows[k] == here.row);
            }
            lemma_told_row(was, me, from, all, test, condition, on, w, here);
        }
        lemma_some_pass(w, left, at, given, rows, passes);
        if holds {
            let k = choose|k: int|
                0 <= k < f.rows.len() && row_meets(on, on_row(s, cols, #[trigger] f.rows[k]), all);
            assert(is_of(rows, f.rows[k]));
            let i = choose|i: int| 0 <= i < rows.len() && (#[trigger] rows[i]).row == f.rows[k];
            assert(passes(rows[i].row));
        }
        if exists|i: int| 0 <= i < rows.len() && passes((#[trigger] rows[i]).row) {
            let i = choose|i: int| 0 <= i < rows.len() && passes((#[trigger] rows[i]).row);
            assert(has_row(f, rows[i].row));
            let k = choose|k: int| 0 <= k < f.rows.len() && #[trigger] f.rows[k] == rows[i].row;
            assert(row_meets(on, on_row(s, cols, f.rows[k]), all));
        }
    }
}

/// The scalar counts them.
#[verifier::spinoff_prover]
proof fn lemma_nested(
    was: Lowering,
    me: Lowering,
    from: Table,
    table: Table,
    to: Table,
    all: Seq<Text>,
    test: Predicate,
    passed: Seq<Term>,
    left: form::Plan,
    counted: form::Plan,
    told: formal::Json,
    scalar: Term,
    none: Term,
    r: Predicate,
    may: spec_fn(Ground, Flow) -> bool,
)
    requires
        was.whole() == me.whole(),
        was.elements() == me.elements(),
        flows(me, to, first_from(cols_of(from), may)),
        cols_of(to) == cols_of(from),
        has_most(names(me), names(was)),
        asks_rows(was, from, all, test),
        all.no_duplicates() && passed.len() == all.len(),
        forall|k: int| 0 <= k < all.len() ==> reads_field(was, table, all[k], #[trigger] passed[k]),
        forall|p: means::Plan| #[trigger]
            says_plan(left.formal(), p) ==> (p matches means::Plan::Filter { input, condition }
                && says_plan(to.plan.formal(), *input) && says(test.formal(), condition)),
        forall|p: means::Plan| #[trigger]
            says_plan(counted.formal(), p) ==> crate::told::lookup::counts(p) && says_plan(
                left.formal(),
                *p->Group_input,
            ),
        passed_in(told, all, Seq::new(passed.len(), |k: int| passed[k].formal())),
        scalar.formal() == formal::Json::Object(
            seq![
                ("scalar"@, counted.formal()),
                ("column"@, formal::Json::Str("n"@)),
                ("params"@, told),
            ],
        ),
        forall|w: World, at: Scope| worth(w, none, at, Value::Int(0)),
        forall|p: means::Predicate| #[trigger]
            says(r.formal(), p) ==> crate::tested::made_so(
                p,
                scalar,
                Op::Gt,
                seq![none],
                crate::told::passing::usual_how(),
            ),
    ensures
        answers(was, me, from, table, all, r, may),
{
    hide(settles);
    hide(asks_rows);
    assert forall|on: On, w: World, sc: Scope, holds: bool|
        #![trigger was.fits(table, on, w, sc), true_when(w, r, sc, holds)]
        has_plans(w, names(me)) && was.elements() == Map::<Text, Text>::empty() && was.fits(
            table,
            on,
            w,
            sc,
        ) && settles(ground(w), was.whole(), cols_of(from), all, on, may, holds) implies true_when(
        w,
        r,
        sc,
        holds,
    ) by {
        let given = fields_of(on, all);
        assert(once_each(given)) by {
            assert forall|i: int, j: int| 0 <= i < j < given.len() implies (#[trigger] given[i]).0
                != (#[trigger] given[j]).0 by {
                assert(all[i] != all[j]);
            }
        }
        assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(
            w,
            p,
            sc,
            holds,
        ) by {
            let x = p->Test_0.test;
            let of = Seq::new(passed.len(), |k: int| passed[k].formal());
            lemma_scalar_passes(counted.formal(), "n"@, told, all, of, x);
            let q = *x->Scalar_0;
            let params = x->Scalar_2;
            assert(says_plan(counted.formal(), q));
            let input = *q->Group_input;
            assert(says_plan(left.formal(), input));
            lemma_has_some(was, me, from, to, all, test, input, may, on, w, holds);
            assert forall|i: int| 0 <= i < params.len() implies (#[trigger] params[i]).0
                == given[i].0 && gives(w, params[i].1, sc, given[i].1) by {
                assert(says_term(of[i], params[i].1));
                assert(reads_field(was, table, all[i], passed[i]));
                assert(worth(w, passed[i], sc, seen(on, all[i])));
            }
            lemma_some_tells(w, p, scalar, none, sc, given, holds);
        }
    }
}

} // verus!
