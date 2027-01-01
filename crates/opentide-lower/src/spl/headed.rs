//! `head`: the first rows of a table in its order.
//!
//! What is proved: the rows that `head_command` takes, as they were. A command that only a number
//! or `limit=` follows is told of ([`told_cut`]), where the table before it runs in an order that
//! is known: of one that nobody says, the engine picks the first rows, and the meaning has none to
//! compare them with.
//!
//! Left out, by name: a number that a `keep` cannot hold (2^32 and more), which is a box. A
//! number that is not written in digits alone (`head +5`), `head 0`, and a condition are boxes in
//! the meaning too.
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{digits_value, leading};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::MissingKey;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::stopped::carries;
#[cfg(verus_keep_ghost)]
use super::Lowering;
#[cfg(verus_keep_ghost)]
use super::cells::lemma_same_self;
#[cfg(verus_keep_ghost)]
use super::firsts::{counts, keeps, lemma_first_told, upto};
#[cfg(verus_keep_ghost)]
use super::flows::{as_told, cols_of, flows, lemma_goes_on_itself, names, order_known};
#[cfg(verus_keep_ghost)]
use super::meaning::stages::rows::{cut_said, how_many, option, options_in, same_rows, whole};
#[cfg(verus_keep_ghost)]
use super::meaning::stages::{Flow, command};
#[cfg(verus_keep_ghost)]
use super::plain::Does;
use super::plain::{Cut, Stage};
#[cfg(verus_keep_ghost)]
use super::staged::{given, stage_said};
#[cfg(verus_keep_ghost)]
use super::table::Running;
use super::table::Table;
use super::time::characters;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{From as Who, Keys, Limit};
#[cfg(verus_keep_ghost)]
use crate::made::nodes::{by_whom, is_node, lemma_count};
use crate::profile::Profile;
#[cfg(verus_keep_ghost)]
use crate::told::plans::{Ground, table_of};

verus! {

// ---- What is said
/// Whether something is said of a `head`: Splunk takes it, and a `keep` can hold its number.
#[verifier::opaque]
pub(in crate::spl) open spec fn told_cut(of: Stage, cut: Cut) -> bool {
    cut_said(of, cut, seq!["limit"@]) && how_many(of, cut)->0 <= u32::MAX
}

/// Whether an order is one that the first rows can be told of.
pub(in crate::spl) open spec fn runs_known(order: Running) -> bool {
    order is By
}

} // verus!

// ---- The code
/// The number that a text of digits writes. None where it is no such text, or the number has more
/// than 32 bits.
#[verus_spec(r =>
    ensures
        match r {
            Some(n) => whole(of@) == Some(n as nat),
            None => whole(of@) matches Some(n) ==> n > u32::MAX,
        },
)]
pub(super) fn count_of(of: &str) -> Option<u32> {
    let s = characters(of);
    if s.is_empty() {
        return None;
    }
    let mut n: u32 = 0;
    let mut i = 0;
    proof! {
        assert(s@.take(0) =~= Seq::empty());
        assert(s@.skip(0) =~= s@);
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= s@.len(),
            s@ == of@,
            n == digits_value(s@.take(i as int)),
            leading(s@) == i + leading(s@.skip(i as int)),
        decreases s@.len() - i,
    ))]
    while i < s.len() {
        let c = s[i];
        proof! {
            let rest = s@.skip(i as int);
            assert(rest[0] == c);
            assert(rest.skip(1) =~= s@.skip(i + 1));
            let upto = s@.take(i + 1);
            assert(upto.drop_last() =~= s@.take(i as int));
            assert(upto.last() == c);
        }
        if !c.is_ascii_digit() {
            proof! { assert(leading(s@.skip(i as int)) == 0); }
            return None;
        }
        let one = c as u32 - 48;
        let ten = n.checked_mul(10);
        let more = match ten {
            Some(ten) => ten.checked_add(one),
            None => None,
        };
        #[expect(
            clippy::question_mark,
            reason = "the proof stands where nothing is given"
        )]
        let Some(more) = more else {
            proof! {
                lemma_value_grows(s@, (i + 1) as nat);
                assert(s@.take(s@.len() as int) =~= s@);
            }
            return None;
        };
        n = more;
        i += 1;
    }
    proof! {
        assert(s@.take(s@.len() as int) =~= s@);
        assert(s@.skip(s@.len() as int) =~= Seq::empty());
    }
    Some(n)
}

/// An option, where a stage has it: none where it has another, or this one twice.
#[verus_spec(r =>
    ensures
        match r {
            Some(value) => options_in(*of, seq![name@]) && option(*of, name@) == match value { Some(t) => Some(t@), None => None },
            None => !options_in(*of, seq![name@]),
        },
)]
#[expect(
    clippy::option_option,
    reason = "an option that is not there is not one that is refused"
)]
pub(super) fn only_option<'a>(of: &'a Stage, name: &str) -> Option<Option<&'a str>> {
    let all = of.options.as_slice();
    proof! {
        assert(seq![name@][0] == name@);
        assert forall|x: Text| #[trigger] seq![name@].contains(x) implies x == name@ by {}
    }
    if all.is_empty() {
        return Some(None);
    }
    let one = &all[0];
    if one.joins || one.name.as_str() != name {
        proof! {
            if options_in(*of, seq![name@]) {
                assert(seq![name@].contains(of.options@[0].name@));
            }
        }
        return None;
    }
    if all.len() > 1 {
        proof! {
            if options_in(*of, seq![name@]) {
                assert(seq![name@].contains(of.options@[1].name@));
                assert(of.options@[0].name@ != of.options@[1].name@);
            }
        }
        return None;
    }
    proof! { assert(of.options@[0].name@ == name@); }
    Some(Some(one.value.as_str()))
}

/// `limit=`, where a stage has it: none where it has another option, or this one twice.
#[verus_spec(r =>
    ensures
        match r {
            Some(limit) => options_in(*of, seq!["limit"@]) && option(*of, "limit"@) == match limit { Some(t) => Some(t@), None => None },
            None => !options_in(*of, seq!["limit"@]),
        },
)]
#[expect(
    clippy::option_option,
    reason = "an option that is not there is not one that is refused"
)]
pub(super) fn limit_of(of: &Stage) -> Option<Option<&str>> {
    only_option(of, "limit")
}

/// How many rows a `head` or a `tail` keeps, and whether the search says so. None where it is one
/// of which nothing is said.
#[verus_spec(r =>
    ensures
        match r {
            Some((n, _)) => cut_said(*of, *cut, seq!["limit"@]) && how_many(*of, *cut) == Some(n as nat),
            None => !told_cut(*of, *cut),
        },
)]
pub(super) fn cut_of(of: &Stage, cut: &Cut) -> Option<(u32, bool)> {
    proof! { reveal(told_cut); }
    if cut.other {
        return None;
    }
    let limit = limit_of(of)?;
    let written = match (limit, &cut.number) {
        (Some(_), Some(_)) => return None,
        (Some(limit), None) => limit,
        (None, Some(number)) => number.as_str(),
        // A part that is no number and no option.
        (None, None) => return Some((10, false)),
    };
    let n = count_of(written)?;
    if n == 0 {
        return None;
    }
    Some((n, true))
}

/// A number of rows, and who sets it: the search, or Splunk where it does not say.
#[verus_spec(r => ensures counts(r.formal(), n as nat))]
pub(super) fn limited(n: u32, stated: bool) -> Limit<u32> {
    proof! {
        assert forall|c: opentide_semantics::module::Choice<nat>| #[trigger]
            opentide_semantics::form::count(n.formal()) == Some(c)
            || opentide_semantics::form::count(by_whom(n.formal(), Who::Default)) == Some(c)
            implies c == opentide_semantics::module::Choice::Set(n as nat) by {
            lemma_count(n, c);
        }
    }
    if stated {
        Limit::stated(n)
    } else {
        Limit::by(Who::Default, n)
    }
}

/// `head`: the first rows in the running order, 10 without a number.
#[verus_spec(r =>
    ensures
        match r {
            Ok(to) => (forall|me: Lowering| #[trigger] carries(me, table, me, to)) && forall|me: Lowering, first: bool| #![trigger stage_said(me, table, me, to, *of, first)]
                of.does == Does::Head(*cut) ==> stage_said(me, table, me, to, *of, first),
            Err(from) => from == table && !(of.name@ == "head"@ && told_cut(*of, *cut)),
        },
)]
pub(super) fn headed(
    profile: &Profile,
    of: &Stage,
    cut: &Cut,
    table: Table,
) -> Result<Table, Table> {
    if of.name.as_str() != "head" {
        return Err(table);
    }
    let Some((n, stated)) = cut_of(of, cut) else {
        return Err(table);
    };
    let order = table.running(profile);
    let limit = limited(n, stated);
    proof_decl! { let ghost (from, by, most) = (table, order.formal(), limit.formal()); }
    let to = Table {
        plan: table.plan.keep(limit, Keys::None, order),
        ..table
    };
    proof! {
        let start = seq![("input"@, from.plan.formal()), ("n"@, most), ("per"@, formal::Json::List(Seq::empty()))];
        assert(start + Seq::<(Text, formal::Json)>::empty() =~= start);
        assert(crate::made::each(Seq::<crate::form::Term>::empty()) == formal::Json::List(Seq::empty())) by {
            assert(crate::made::each(Seq::<crate::form::Term>::empty())->List_0 =~= Seq::empty());
        }
        let fields = start + seq![("order"@, by)];
        reveal_strlit("node");
        reveal_strlit("input");
        reveal_strlit("n");
        reveal_strlit("per");
        reveal_strlit("order");
        assert("node"@.len() == 4 && "input"@.len() == 5 && "n"@.len() == 1 && "per"@.len() == 3 && "order"@[0] == 'o' && "order"@.len() == 5 && "input"@[0] == 'i');
        assert forall|me: Lowering| #[trigger] carries(me, from, me, to) by {
            lemma_goes_on_itself(me);
            super::stopped::lemma_carries_first(me, from, me, to, fields);
        }
        assert forall|me: Lowering, first: bool| #![trigger stage_said(me, from, me, to, *of, first)]
            of.does == Does::Head(*cut) implies stage_said(me, from, me, to, *of, first) by {
            lemma_headed(me, from, to, *of, first, *cut, n as nat, most, by);
        }
    }
    Ok(to)
}

verus! {

/// The number that the first digits of a text write is no greater than that of all.
proof fn lemma_value_grows(s: Text, n: nat)
    requires
        n <= s.len(),
    ensures
        digits_value(s.take(n as int)) <= digits_value(s),
    decreases s.len() - n,
{
    if n == s.len() {
        assert(s.take(n as int) =~= s);
    } else {
        let more = s.take(n as int + 1);
        assert(more.drop_last() =~= s.take(n as int));
        lemma_value_grows(s, n + 1);
    }
}

/// The rows of a table are as they are.
pub(in crate::spl) proof fn lemma_same_rows(cols: super::meaning::Layout, rows: Seq<Record>)
    ensures
        same_rows(cols, rows, rows),
{
}

#[verifier::spinoff_prover]
proof fn lemma_headed(
    me: Lowering,
    from: Table,
    to: Table,
    of: Stage,
    first: bool,
    cut: Cut,
    n: nat,
    most: formal::Json,
    by: formal::Json,
)
    requires
        of.does == Does::Head(cut),
        of.name@ == "head"@,
        cut_said(of, cut, seq!["limit"@]),
        how_many(of, cut) == Some(n),
        counts(most, n),
        from.order matches Running::By(keys) ==> super::table::runs_by(by, keys@),
        to == (Table { plan: to.plan, ..from }),
        is_node(
            to.plan.formal(),
            "keep"@,
            seq![
                ("input"@, from.plan.formal()),
                ("n"@, most),
                ("per"@, formal::Json::List(Seq::empty())),
            ] + seq![("order"@, by)],
        ),
    ensures
        stage_said(me, from, me, to, of, first),
{
    lemma_goes_on_itself(me);
    if runs_known(from.order) {
        let (whole, cols, all) = (me.whole(), cols_of(from), names(me));
        let keys = super::table::keys_of(from.order);
        let none = Seq::<formal::Json>::empty();
        assert(keeps(to.plan.formal(), from.plan.formal(), n, none, MissingKey::Drop, keys)) by {
            let start = seq![
                ("input"@, from.plan.formal()),
                ("n"@, most),
                ("per"@, formal::Json::List(none)),
            ];
            assert(start + Seq::<(Text, formal::Json)>::empty() =~= start);
            assert(counts(most, n) && super::table::runs_by(by, keys));
        }
        assert forall|may: spec_fn(Ground, Flow) -> bool| #[trigger]
            flows(me, from, may) implies flows(me, to, given(whole, of, first, may)) by {
            let more = given(whole, of, first, may);
            reveal(flows);
            let values = choose|values: spec_fn(Ground, Record) -> Seq<Value>| #[trigger]
                order_known(all, from.order, values) && table_of(
                    from.plan.formal(),
                    all,
                    as_told(whole, cols, from.order, values, may),
                );
            assert forall|g: Ground, f: Flow| #[trigger] may(g, f) && f.cols == cols implies more(
                g,
                Flow { rows: upto(f.rows, n), cols },
            ) by {
                let after = Flow { rows: upto(f.rows, n), cols };
                reveal_strlit("head");
                assert(same_rows(cols, after.rows, after.rows));
                assert(command(super::flows::asks_of(g, whole), of, first, f, after));
            }
            lemma_first_told(
                all,
                whole,
                cols,
                from.plan.formal(),
                to.plan.formal(),
                n,
                MissingKey::Drop,
                from.order,
                values,
                may,
                more,
            );
        }
    }
}

} // verus!
