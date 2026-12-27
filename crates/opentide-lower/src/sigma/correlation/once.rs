//! The rows whose values a correlation adds up: those of every rule, or one of each event.
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Scope, Stop, Table, taken};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::keys::{as_keys, those};
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{World, table};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::spelled::{lemma_const, lemma_field, lemma_open_term};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{
    Record, Text, Value as Means, column, key, lemma_one_is_settled, lemma_one_is_the_same_key, one,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::{KeepTies, ListKey, PastKeep};
#[cfg(verus_keep_ghost)]
use opentide_sigma::rule::{Correlation, Word};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::super::correlated::{self, Rules, are_read, choice, fields_of, has_same, one_event};
use super::super::unknown;
#[cfg(verus_keep_ghost)]
use super::is_whole;
#[cfg(verus_keep_ghost)]
use super::says::{
    by_column, has_once, have_the_same, held, nests, reads_once, rows_of, same_rows_of, same_under,
    seen, value_column,
};
use super::{Whole, by, counted};
use crate::called::in_a_list;
use crate::form::{Constant, Keys, Limit, Order, Plan, Term};
#[cfg(verus_keep_ghost)]
use crate::form::{Unknown, Value as _};
#[cfg(verus_keep_ghost)]
use crate::made::{each, nodes, says_plan, says_term, term_opens, terms_say};
#[cfg(verus_keep_ghost)]
use crate::told::groups::one::{is_one_of_each, key_if_any, keys_at_rows, lemma_keep_one_tells};
#[cfg(verus_keep_ghost)]
use crate::told::rows::within;
#[cfg(verus_keep_ghost)]
use crate::told::windowed::ones;
#[cfg(verus_keep_ghost)]
use crate::told::{gives, worth};
use crate::words::MissingKey;

impl Whole<'_> {
    /// The rows that the numbers are taken of. An event that two rules match has a row for each,
    /// and the product adds its value up for each or once, which is asked also where one rule has
    /// two conditions, or could not match an event twice. "Once" is once for each group and value:
    /// an alias can give two rules a field each. Where a rule is a correlation itself this is not
    /// asked, so an event that two plain rules beside it match gives its value for each.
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
        proof! { lemma_event_worth(event, why, a, b); }
        let names = self.set_columns();
        proof_decl! { let ghost cols = names@.map_values(|name: String| name@); }
        let per = keys(event, &names);
        proof_decl! { let ghost terms = per@; }
        // Rows that have the same are of one event, so which of them stays is all one.
        let any = Order(Vec::new());
        proof! { assert(any.formal()->List_0 =~= Seq::empty()); }
        let r = input.keep(Limit::stated(1), Keys::by(per, MissingKey::Alone), any);
        proof! {
            assert forall|rules: Rules, p: means::Plan|
                #[trigger] is_whole(*self, rules) && #[trigger] says_plan(r.formal(), p)
                    implies exists|q: means::Plan| #[trigger] says_plan(input.formal(), q)
                        && reads_once(rules, *self.of, q, p) by {
                assert(seq![("input"@, input.formal()), ("n"@, 1u32.formal()), ("per"@, each(terms))]
                    + seq![("missing_key"@, MissingKey::Alone.formal())]
                    + seq![("order"@, formal::Json::List(Seq::empty()))] =~= seq![
                        ("input"@, input.formal()),
                        ("n"@, 1u32.formal()),
                        ("per"@, each(terms)),
                        ("missing_key"@, MissingKey::Alone.formal()),
                        ("order"@, formal::Json::List(Seq::empty())),
                    ]);
                lemma_kept(r.formal(), input.formal(), terms, p);
                lemma_one_read(rules, *self.of, p, terms, cols);
            }
        }
        r
    }

    /// The columns with the group and the values of a row.
    #[verus_spec(r =>
        ensures
            forall|rules: Rules| #[trigger] is_whole(*self, rules)
                ==> are_set(*self.of, r@.map_values(|name: String| name@)),
    )]
    fn set_columns(&self) -> Vec<String> {
        let keys = self.keys();
        let mut names: Vec<String> = Vec::with_capacity(keys.len());
        let mut n = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                n <= keys@.len(),
                names@.len() == n,
                forall|k: int| 0 <= k < n ==> (#[trigger] names@[k])@ == by_column(keys@[k].text@),
            decreases keys@.len() - n,
        ))]
        while n < keys.len() {
            names.push(by(&keys[n].text));
            n += 1;
        }
        let fields = self.fields();
        n = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                n <= fields@.len(),
                names@.len() == keys@.len() + n,
                forall|k: int| 0 <= k < keys@.len() ==> (#[trigger] names@[k])@ == by_column(keys@[k].text@),
                forall|k: int| 0 <= k < n ==> names@[keys@.len() + k]@ == value_column((#[trigger] fields@[k]).text@),
            decreases fields@.len() - n,
        ))]
        while n < fields.len() {
            names.push(counted(&fields[n].text));
            n += 1;
        }
        proof! {
            assert forall|rules: Rules| #[trigger] is_whole(*self, rules) implies are_set(
                *self.of,
                names@.map_values(|name: String| name@),
            ) by {
                lemma_set(*self.of, keys@, names@);
            }
        }
        names
    }
}

/// The event as a key, and what each of some columns has as one.
#[verus_spec(r =>
    ensures
        r@.len() == 1 + names@.len(),
        r@[0] == event,
        forall|k: int| 0 <= k < names@.len() ==> #[trigger] holds_column(r@[1 + k], names@[k]@),
)]
fn keys(event: Term, names: &[String]) -> Vec<Term> {
    let mut all = vec![event];
    let mut n = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n <= names@.len(),
            all@.len() == 1 + n,
            all@[0] == event,
            forall|k: int| 0 <= k < n ==> #[trigger] holds_column(all@[1 + k], names@[k]@),
        decreases names@.len() - n,
    ))]
    while n < names.len() {
        proof_decl! { let ghost before = all@; }
        let field = Term::field(&names[n], None);
        proof! { lemma_column_worth(field, names@[n as int]@); }
        proof_decl! { let ghost (column, name) = (field, names@[n as int]@); }
        let of = in_a_list(field);
        proof! {
            assert forall|w: World, at: Scope| #[trigger] worth(w, of, at, held(seen(at.row, name))) by {
                assert(worth(w, column, at, seen(at.row, name)));
            }
            assert(holds_column(of, name));
        }
        all.push(of);
        proof! {
            assert forall|k: int| 0 <= k < n + 1 implies #[trigger] holds_column(all@[1 + k], names@[k]@) by {
                if k < n {
                    assert(all@[1 + k] == before[1 + k]);
                }
            }
        }
        n += 1;
    }
    all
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
            assert(are_read(false, rows.len(), same_rows_of(of, rows), left));
            assert(rows =~= rows_of(rows, left));
        }
    }
}

/// Whether some columns are those with the group and the values.
spec fn are_set(of: Correlation, names: Seq<Text>) -> bool {
    &&& forall|i: int|
        0 <= i < of.group_by@.len() ==> names.contains(
            by_column((#[trigger] of.group_by@[i]).text@),
        )
    &&& forall|i: int|
        0 <= i < fields_of(of).len() ==> names.contains(
            value_column((#[trigger] fields_of(of)[i]).text@),
        )
    &&& forall|k: int| 0 <= k < names.len() ==> is_set(of, #[trigger] names[k])
}

/// Whether a column is one of them.
spec fn is_set(of: Correlation, name: Text) -> bool {
    ||| exists|i: int|
        0 <= i < of.group_by@.len() && name == by_column((#[trigger] of.group_by@[i]).text@)
    ||| exists|i: int|
        0 <= i < fields_of(of).len() && name == value_column((#[trigger] fields_of(of)[i]).text@)
}

/// The columns of the keys, each once, and of the values are all.
proof fn lemma_set(of: Correlation, keys: Seq<&Word>, names: Seq<String>)
    requires
        super::are_once(keys, of.group_by@),
        names.len() == keys.len() + fields_of(of).len(),
        forall|k: int| 0 <= k < keys.len() ==> (#[trigger] names[k])@ == by_column(keys[k].text@),
        forall|k: int|
            0 <= k < fields_of(of).len() ==> names[keys.len() + k]@ == value_column(
                (#[trigger] fields_of(of)[k]).text@,
            ),
    ensures
        are_set(of, names.map_values(|name: String| name@)),
{
    let all = names.map_values(|name: String| name@);
    assert forall|i: int| 0 <= i < of.group_by@.len() implies all.contains(
        by_column((#[trigger] of.group_by@[i]).text@),
    ) by {
        let j = choose|j: int|
            0 <= j < keys.len() && (#[trigger] keys[j]).text@ == of.group_by@[i].text@;
        assert(all[j] == names[j]@);
    }
    assert forall|i: int| 0 <= i < fields_of(of).len() implies all.contains(
        value_column((#[trigger] fields_of(of)[i]).text@),
    ) by {
        assert(all[keys.len() + i] == names[keys.len() + i]@);
    }
    assert forall|k: int| 0 <= k < all.len() implies is_set(of, #[trigger] all[k]) by {
        assert(all[k] == names[k]@);
        if k < keys.len() {
            assert(of.group_by@.contains(*keys[k]));
            let i = choose|i: int| 0 <= i < of.group_by@.len() && of.group_by@[i] == *keys[k];
            assert(all[k] == by_column(of.group_by@[i].text@));
        } else {
            let i = k - keys.len();
            let field = fields_of(of)[i];
            assert(names[keys.len() + i]@ == value_column(field.text@));
        }
    }
}

/// Whether a term is what a column has, as a key that every row has.
spec fn holds_column(of: Term, name: Text) -> bool {
    forall|w: World, at: Scope| #[trigger] worth(w, of, at, held(seen(at.row, name)))
}

/// What a term that names a column is worth.
proof fn lemma_column_worth(of: Term, name: Text)
    requires
        forall|x: means::Term| #[trigger]
            says_term(of.formal(), x) ==> x == means::Term::Field(name, None),
    ensures
        forall|w: World, at: Scope| #[trigger] worth(w, of, at, seen(at.row, name)),
{
    assert forall|w: World, at: Scope| #[trigger] worth(w, of, at, seen(at.row, name)) by {
        assert forall|x: means::Term| #[trigger] says_term(of.formal(), x) implies gives(
            w,
            x,
            at,
            seen(at.row, name),
        ) by {
            reveal(gives);
            assert forall|here: Scope| #[trigger] crate::told::alike(here, at) implies (
            opentide_semantics::meaning::term(w, x, here) matches Ok(u) && u == seen(
                at.row,
                name,
            )) by {
                lemma_field(w, name, None, here);
            }
        }
    }
}

/// Whether a plan is a `keep` of one row of each key that some terms are.
spec fn keeps_one(p: means::Plan, per: Seq<Term>) -> bool {
    p matches means::Plan::Keep { n, per: by, order, ties, past, .. } && {
        &&& n == means::Choice::Set(1nat)
        &&& terms_say(each(per), by.terms)
        &&& by.list == means::Choice::Set(ListKey::Whole)
        &&& by.missing == Some(means::Choice::Set(MissingKey::Alone))
        &&& order == means::Choice::Set(Seq::<means::OrderKey>::empty())
        &&& ties == means::Choice::Set(KeepTies::Pick)
        &&& past == means::Choice::Set(PastKeep::Cut)
    }
}

/// What the definition reads the node as.
proof fn lemma_kept(j: formal::Json, input: formal::Json, per: Seq<Term>, p: means::Plan)
    requires
        says_plan(j, p),
        nodes::is_node(
            j,
            "keep"@,
            seq![
                ("input"@, input),
                ("n"@, 1u32.formal()),
                ("per"@, each(per)),
                ("missing_key"@, MissingKey::Alone.formal()),
                ("order"@, formal::Json::List(Seq::empty())),
            ],
        ),
    ensures
        keeps_one(p, per),
        says_plan(input, *p->Keep_input),
{
    crate::made::lemma_keep_one(j, input, per, p);
}

/// The first key of a row: its event where that counts once, and else none.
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

/// So the open term is worth that key.
proof fn lemma_event_worth(event: Term, why: Unknown, a: Term, b: Term)
    requires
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
        is_event(event),
{
    assert forall|w: World, at: Scope| #[trigger] worth(w, event, at, event_of(w.env)(at.row)) by {
        assert forall|x: means::Term| #[trigger] says_term(event.formal(), x) implies gives(
            w,
            x,
            at,
            event_of(w.env)(at.row),
        ) by {
            lemma_event(w, x, event, why, a, b, at);
        }
    }
}

/// Whether a term is that key.
spec fn is_event(of: Term) -> bool {
    forall|w: World, at: Scope| #[trigger] worth(w, of, at, event_of(w.env)(at.row))
}

/// All keys of a row.
spec fn keys_of_row(e: Env, names: Seq<Text>) -> spec_fn(Record) -> Seq<Means> {
    |row: Record| seq![event_of(e)(row)] + names.map_values(|name: Text| held(seen(row, name)))
}

/// The node keeps the rows that are read.
proof fn lemma_one_read(
    rules: Rules,
    of: Correlation,
    p: means::Plan,
    per: Seq<Term>,
    names: Seq<Text>,
)
    requires
        !nests(rules, of),
        of.kind matches Some(kind) && correlated::adds_up(kind.text@),
        keeps_one(p, per),
        are_set(of, names),
        per.len() == 1 + names.len(),
        is_event(per[0]),
        forall|k: int| 0 <= k < names.len() ==> #[trigger] holds_column(per[1 + k], names[k]),
    ensures
        reads_once(rules, of, *p->Keep_input, p),
{
    let q = *p->Keep_input;
    let terms = p->Keep_per.terms;
    assert forall|w: World, at: Scope| has_once(rules, of, w, q, #[trigger] table(w, p, at)) by {
        let e = w.env;
        let values = keys_of_row(e, names);
        assert forall|here: Scope, k: int|
            within(here, at) && 0 <= k < terms.len() implies #[trigger] gives(
            w,
            terms[k],
            here,
            values(here.row)[k],
        ) by {
            assert(each(per)->List_0[k] == per[k].formal());
            assert(says_term(per[k].formal(), terms[k]));
            if k > 0 {
                assert(holds_column(per[1 + (k - 1)], names[k - 1]));
                assert(worth(w, per[k], here, held(seen(here.row, names[k - 1]))));
            } else {
                assert(worth(w, per[0], here, event_of(e)(here.row)));
            }
        }
        lemma_keep_one_tells(w, p, at, values);
        if let Ok(rows) = table(w, q, at.part(0)) {
            let out = table(w, p, at)->Ok_0;
            let which = choose|which: Seq<int>| #[trigger]
                is_one_of_each(which, keys_at_rows(rows, values), rows.len()) && out == those(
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
            lemma_kept_are_read(e, of, names, rows, which);
        }
    }
}

/// One row of each key and all without one are those that are read.
proof fn lemma_kept_are_read(
    e: Env,
    of: Correlation,
    names: Seq<Text>,
    rows: Table,
    which: Seq<int>,
)
    requires
        are_set(of, names),
        is_one_of_each(which, keys_at_rows(rows, keys_of_row(e, names)), rows.len()),
    ensures
        are_read(choice(e, "repeated_event"@, 2) == 1, rows.len(), same_rows_of(of, rows), which),
{
    let once = choice(e, "repeated_event"@, 2) == 1;
    let at = keys_at_rows(rows, keys_of_row(e, names));
    let same = same_rows_of(of, rows);
    assert forall|i: int| 0 <= i < rows.len() implies #[trigger] at(i) is None == (!once || seen(
        rows[i].row,
        "$id"@,
    ) is Missing) by {
        lemma_has_keys(e, names, rows[i].row);
    }
    assert forall|i: int| 0 <= i < rows.len() implies #[trigger] which.contains(i) || once
        && has_same(same, which, i) by {
        if at(i) is Some {
            let k = choose|k: int| 0 <= k < which.len() && at(#[trigger] which[k]) == at(i);
            lemma_same_keys(e, of, names, rows[i].row, rows[which[k]].row);
            assert(same(i, which[k]));
        }
    }
    if once {
        assert forall|k: int, l: int| 0 <= k < l < which.len() implies !same(
            #[trigger] which[k],
            #[trigger] which[l],
        ) by {
            if same(which[k], which[l]) {
                assert(at(which[k]) is Some);
                lemma_same_keys(e, of, names, rows[which[k]].row, rows[which[l]].row);
            }
        }
    }
}

/// A row lacks a key only where its event is none or is not one.
proof fn lemma_has_keys(e: Env, names: Seq<Text>, row: Record)
    ensures
        key_if_any(keys_of_row(e, names)(row)) is None == (event_of(e)(row) is Missing),
{
    let values = keys_of_row(e, names)(row);
    let all = ones(values);
    lemma_one_is_settled(column(Means::Map(row), "$id"@));
    assert(all[0] == event_of(e)(row));
    assert forall|k: int| 0 < k < all.len() implies !((#[trigger] all[k]) is Missing) by {
        let v = seen(row, names[k - 1]);
        assert(values[k] == held(v));
        lemma_one_is_settled(column(Means::Map(row), names[k - 1]));
        lemma_held_there(v);
    }
}

/// A value in a list, or the empty list, is there.
proof fn lemma_held_there(v: Means)
    requires
        one(v) == v,
    ensures
        !(one(held(v)) is Missing),
{
    reveal_with_fuel(Seq::filter, 3);
    assert(seq![v].drop_last() =~= Seq::empty());
    reveal_with_fuel(one, 3);
}

/// Two rows of known events have the same keys where they have the same.
proof fn lemma_same_keys(e: Env, of: Correlation, names: Seq<Text>, a: Record, b: Record)
    requires
        are_set(of, names),
        choice(e, "repeated_event"@, 2) == 1,
        !(seen(a, "$id"@) is Missing),
    ensures
        (key_if_any(keys_of_row(e, names)(a)) == key_if_any(keys_of_row(e, names)(b)))
            == have_the_same(of, a, b),
{
    let (x, y) = (keys_of_row(e, names)(a), keys_of_row(e, names)(b));
    lemma_has_keys(e, names, a);
    lemma_has_keys(e, names, b);
    assert forall|k: int| 0 <= k < x.len() implies #[trigger] as_keys(ones(x))[k] == key(x[k]) by {
        lemma_one_is_the_same_key(x[k]);
    }
    assert forall|k: int| 0 <= k < y.len() implies #[trigger] as_keys(ones(y))[k] == key(y[k]) by {
        lemma_one_is_the_same_key(y[k]);
    }
    if have_the_same(of, a, b) {
        assert forall|k: int| 0 <= k < x.len() implies as_keys(ones(x))[k] == as_keys(
            ones(y),
        )[k] by {
            if k > 0 {
                assert(is_set(of, names[k - 1]));
                assert(same_under(names[k - 1], a, b));
            }
        }
        assert(as_keys(ones(x)) =~= as_keys(ones(y)));
    }
    if key_if_any(x) == key_if_any(y) {
        assert(as_keys(ones(x))[0] == as_keys(ones(y))[0]);
        assert(one_event(seen(a, "$id"@), seen(b, "$id"@)));
        assert forall|name: Text| names.contains(name) implies #[trigger] same_under(
            name,
            a,
            b,
        ) by {
            let k = choose|k: int| 0 <= k < names.len() && names[k] == name;
            assert(as_keys(ones(x))[k + 1] == as_keys(ones(y))[k + 1]);
            assert(x[k + 1] == held(seen(a, name)));
            assert(y[k + 1] == held(seen(b, name)));
        }
    }
}

} // verus!
