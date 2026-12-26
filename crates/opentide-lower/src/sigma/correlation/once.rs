//! The rows whose values a correlation adds up: those of every rule, or one of each event.
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Scope, Stop, Table, Tuple, taken};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::keys::those;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{World, table};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::spelled::{lemma_const, lemma_field, lemma_open_term, nth_term};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Value as Means, column, key, lemma_one_is_settled};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::{KeepTies, ListKey, PastKeep};
#[cfg(verus_keep_ghost)]
use opentide_sigma::rule::Correlation;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::super::correlated::{self, Rules, are_read, choice};
use super::super::unknown;
use super::Whole;
#[cfg(verus_keep_ghost)]
use super::is_whole;
#[cfg(verus_keep_ghost)]
use super::says::{has_once, ids_of, nests, reads_once, rows_of, seen};
use crate::form::{Constant, Keys, Limit, Order, Plan, Term};
#[cfg(verus_keep_ghost)]
use crate::form::{Unknown, Value as _};
#[cfg(verus_keep_ghost)]
use crate::made::{nodes, says_plan, says_term, term_opens};
#[cfg(verus_keep_ghost)]
use crate::told::gives;
#[cfg(verus_keep_ghost)]
use crate::told::groups::one::{is_one_of_each, keys_at_rows, lemma_keep_one_tells};
#[cfg(verus_keep_ghost)]
use crate::told::rows::within;
use crate::words::MissingKey;

impl Whole<'_> {
    /// The rows that the numbers are taken of. An event that two rules match has a row for each,
    /// and the product adds its value up for each or once. What another correlation found is no
    /// event, and stays as it is.
    #[verus_spec(r =>
        ensures
            forall|rules: Rules, p: means::Plan|
                #[trigger] is_whole(*self, rules) && #[trigger] says_plan(r.formal(), p)
                    ==> exists|q: means::Plan| #[trigger] says_plan(input.formal(), q)
                        && reads_once(rules, *self.of, q, p),
    )]
    pub(super) fn once(&self, input: Plan) -> Plan {
        if self.nested || !adds_up(self.kind) {
            proof! {
                assert forall|rules: Rules, p: means::Plan|
                    #[trigger] is_whole(*self, rules) && #[trigger] says_plan(input.formal(), p)
                        implies reads_once(rules, *self.of, p, p) by {
                    lemma_all_read(rules, *self.of, p);
                }
            }
            return input;
        }
        let why = unknown("repeated_event");
        let missing = Term::constant(Constant::Missing);
        let id = Term::field("$id", None);
        proof_decl! { let ghost (a, b) = (missing, id); }
        let event = Term::open(&why, missing, id);
        let per = vec![event];
        proof! {
            assert(per@ =~= seq![event]);
        }
        // An alias can give two rules a field each. Which of the two counts then, nobody says.
        let any = Order(Vec::new());
        proof! { assert(any.formal()->List_0 =~= Seq::empty()); }
        let r = input.keep(Limit::stated(1), Keys::by(per, MissingKey::Alone), any);
        proof! {
            assert forall|rules: Rules, p: means::Plan|
                #[trigger] is_whole(*self, rules) && #[trigger] says_plan(r.formal(), p)
                    implies exists|q: means::Plan| #[trigger] says_plan(input.formal(), q)
                        && reads_once(rules, *self.of, q, p) by {
                assert(seq![("input"@, input.formal()), ("n"@, 1u32.formal()), ("per"@, crate::made::each(seq![event]))]
                    + seq![("missing_key"@, MissingKey::Alone.formal())]
                    + seq![("order"@, formal::Json::List(Seq::empty()))] =~= seq![
                        ("input"@, input.formal()),
                        ("n"@, 1u32.formal()),
                        ("per"@, crate::made::each(seq![event])),
                        ("missing_key"@, MissingKey::Alone.formal()),
                        ("order"@, formal::Json::List(Seq::empty())),
                    ]);
                lemma_kept(r.formal(), input.formal(), event, p);
                lemma_one_read(rules, *self.of, p, event, why, a, b);
            }
        }
        r
    }
}

/// Whether a type takes the values of a field together.
#[verus_spec(r =>
    ensures
        r == correlated::adds_up(kind@),
)]
fn adds_up(kind: &str) -> bool {
    kind == "value_sum"
        || kind == "value_avg"
        || kind == "value_median"
        || kind == "value_percentile"
}

verus! {

/// Where no event is to count once, all rows are read.
proof fn lemma_all_read(rules: Rules, of: Correlation, p: means::Plan)
    requires
        nests(rules, of) || !(of.kind matches Some(kind) && correlated::adds_up(kind.text@)),
    ensures
        reads_once(rules, of, p, p),
{
    assert forall|w: World, at: Scope| has_once(rules, of, w, p, #[trigger] table(w, p, at)) by {
        assert(!correlated::once(w.env, rules, of)) by {
            if nests(rules, of) {
                let n = choose|n: int|
                    0 <= n < of.rules@.len() && #[trigger] correlated::inner(rules, of, n) is Some;
                assert(correlated::inner(rules, of, n) is Some);
            }
        }
        if let Ok(rows) = table(w, p, at) {
            let left = Seq::new(rows.len(), |i: int| i);
            assert forall|i: int| 0 <= i < rows.len() implies #[trigger] left.contains(i) by {
                assert(left[i] == i);
            }
            assert(are_read(false, ids_of(rows), left));
            assert(rows =~= rows_of(rows, left));
        }
    }
}

/// Whether a plan is a `keep` of one row of each value of a term.
spec fn keeps_one(p: means::Plan, event: Term) -> bool {
    p matches means::Plan::Keep { n, per, order, ties, past, .. } && {
        &&& n == means::Choice::Set(1nat)
        &&& per.terms.len() == 1
        &&& says_term(event.formal(), per.terms[0])
        &&& per.list == means::Choice::Set(ListKey::Whole)
        &&& per.missing == Some(means::Choice::Set(MissingKey::Alone))
        &&& order == means::Choice::Set(Seq::<means::OrderKey>::empty())
        &&& ties == means::Choice::Set(KeepTies::Pick)
        &&& past == means::Choice::Set(PastKeep::Cut)
    }
}

/// What the definition reads the node as.
proof fn lemma_kept(j: formal::Json, input: formal::Json, event: Term, p: means::Plan)
    requires
        says_plan(j, p),
        nodes::is_node(
            j,
            "keep"@,
            seq![
                ("input"@, input),
                ("n"@, 1u32.formal()),
                ("per"@, crate::made::each(seq![event])),
                ("missing_key"@, MissingKey::Alone.formal()),
                ("order"@, formal::Json::List(Seq::empty())),
            ],
        ),
    ensures
        keeps_one(p, event),
        says_plan(input, *p->Keep_input),
{
    crate::made::lemma_keep_one(j, input, event, p);
}

/// The key of a row: its event where that counts once, and else none.
spec fn event_of(e: Env) -> spec_fn(Record) -> Means {
    |row: Record|
        if choice(e, "repeated_event"@, 2) == 1 {
            seen(row, "$id"@)
        } else {
            Means::Missing
        }
}

/// The open term gives that key.
proof fn lemma_event(
    w: World,
    x: means::Term,
    event: Term,
    why: Unknown,
    a: Term,
    b: Term,
    at: Scope,
)
    requires
        why.name() == "sigma:"@ + "repeated_event"@,
        x matches means::Term::Open(of) && term_opens(of, why, a.formal(), b.formal()),
        forall|y: means::Term| #[trigger]
            says_term(a.formal(), y) ==> y == means::Term::Const(Means::Missing),
        forall|y: means::Term| #[trigger]
            says_term(b.formal(), y) ==> y == means::Term::Field("$id"@, None),
    ensures
        gives(w, x, at, event_of(w.env)(at.row)),
{
    reveal(gives);
    let open = x->Open_0;
    let xs = open.candidates->0;
    assert(xs[0] == means::Term::Const(Means::Missing));
    assert(xs[1] == means::Term::Field("$id"@, None));
    assert forall|here: Scope| #[trigger] crate::told::alike(here, at) implies (
    opentide_semantics::meaning::term(w, x, here) matches Ok(u) && u == event_of(w.env)(
        at.row,
    )) by {
        lemma_open_term(w, open, here);
        lemma_const(w, Means::Missing, here);
        lemma_field(w, "$id"@, None, here);
        let nth = (w.env.opened)(open.id).nth;
        assert(xs.len() == 2 && open.id == "sigma:"@ + "repeated_event"@);
        if nth == 1 {
            assert(opentide_semantics::meaning::term(w, xs[1], here) == Ok::<Means, Stop>(
                seen(here.row, "$id"@),
            ));
        } else {
            assert(opentide_semantics::meaning::term(w, xs[0], here) == Ok::<Means, Stop>(
                Means::Missing,
            ));
        }
    }
}

/// The node keeps the rows that are read.
proof fn lemma_one_read(
    rules: Rules,
    of: Correlation,
    p: means::Plan,
    event: Term,
    why: Unknown,
    a: Term,
    b: Term,
)
    requires
        !nests(rules, of),
        of.kind matches Some(kind) && correlated::adds_up(kind.text@),
        keeps_one(p, event),
        why.name() == "sigma:"@ + "repeated_event"@,
        forall|x: means::Term| #[trigger]
            says_term(event.formal(), x) ==> (x matches means::Term::Open(of) && term_opens(
                of,
                why,
                a.formal(),
                b.formal(),
            )),
        forall|y: means::Term| #[trigger]
            says_term(a.formal(), y) ==> y == means::Term::Const(Means::Missing),
        forall|y: means::Term| #[trigger]
            says_term(b.formal(), y) ==> y == means::Term::Field("$id"@, None),
    ensures
        reads_once(rules, of, *p->Keep_input, p),
{
    let q = *p->Keep_input;
    assert forall|w: World, at: Scope| has_once(rules, of, w, q, #[trigger] table(w, p, at)) by {
        let e = w.env;
        let value = event_of(e);
        let x = p->Keep_per.terms[0];
        assert forall|here: Scope| #[trigger] within(here, at) implies gives(
            w,
            x,
            here,
            value(here.row),
        ) by {
            lemma_event(w, x, event, why, a, b, here);
        }
        lemma_keep_one_tells(w, p, at, value);
        if let Ok(rows) = table(w, q, at.part(0)) {
            let out = table(w, p, at)->Ok_0;
            let which = choose|which: Seq<int>| #[trigger]
                is_one_of_each(which, keys_at_rows(rows, value), rows.len()) && out == those(
                    rows,
                    which,
                );
            assert(out =~= rows_of(rows, which));
            assert(correlated::once(e, rules, of) == (choice(e, "repeated_event"@, 2) == 1)) by {
                assert forall|n: int| 0 <= n < of.rules@.len() implies #[trigger] correlated::inner(
                    rules,
                    of,
                    n,
                ) is None by {}
            }
            lemma_kept_are_read(e, rows, which);
        }
    }
}

/// One row of each key and all without one are those that are read.
proof fn lemma_kept_are_read(e: Env, rows: Table, which: Seq<int>)
    requires
        is_one_of_each(which, keys_at_rows(rows, event_of(e)), rows.len()),
    ensures
        are_read(choice(e, "repeated_event"@, 2) == 1, ids_of(rows), which),
{
    let once = choice(e, "repeated_event"@, 2) == 1;
    let at = keys_at_rows(rows, event_of(e));
    let ids = ids_of(rows);
    assert forall|i: int| 0 <= i < rows.len() implies #[trigger] at(i) == if once {
        ids[i]
    } else {
        Means::Missing
    } by {
        lemma_one_is_settled(column(Means::Map(rows[i].row), "$id"@));
    }
    assert forall|i: int| 0 <= i < ids.len() implies which.contains(i) || once && exists|k: int|
        0 <= k < which.len() && correlated::one_event(ids[i], #[trigger] ids[which[k]]) by {
        if !(at(i) is Missing) {
            let k = choose|k: int|
                0 <= k < which.len() && !(at(#[trigger] which[k]) is Missing) && key(at(which[k]))
                    == key(at(i));
            assert(correlated::one_event(ids[i], ids[which[k]]));
        }
    }
    if once {
        assert forall|k: int, l: int| 0 <= k < l < which.len() implies !correlated::one_event(
            ids[#[trigger] which[k]],
            ids[#[trigger] which[l]],
        ) by {
            assert(at(which[k]) == ids[which[k]] && at(which[l]) == ids[which[l]]);
        }
    }
}

} // verus!
