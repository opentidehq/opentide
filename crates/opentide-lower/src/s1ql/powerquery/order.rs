//! The order of a table: what it is made of, how it becomes columns of its own, and
//! what a key of it reads.

use crate::form::{Choice, Constant, Json, Op, Order, Predicate, Term};
use crate::words::{Case, Dir, Place, Truth};
use opentide_core::ByteSpan;

use super::super::kind::Kind;
#[cfg(verus_keep_ghost)]
use super::flows::{
    Knows, Ordering, carried, carries, hunted, hunting, is_ours, is_plain, keeps_order, knows,
    lemma_made_name, makes, names_of, neat, neat_key, nth_name, orders, put_in_order, puts_beside,
    rank_of, ways_of,
};
#[cfg(verus_keep_ghost)]
use super::meaning::Hunted;
#[cfg(verus_keep_ghost)]
use super::meaning::cell;
#[cfg(verus_keep_ghost)]
use super::meaning::rows::rank_value;
#[cfg(verus_keep_ghost)]
use super::order_told::{
    asked_ways, carried_into, holds_key, in_items, in_members, keeps_key, lemma_carried_columns,
    lemma_carried_group, lemma_cell_set, lemma_directed, lemma_either, lemma_field_read,
    lemma_first_order, lemma_hidden_ours, lemma_is_text, lemma_lowered, lemma_map_beside,
    lemma_nth_alone, lemma_open_order, lemma_rank_settled, lemma_ranked, lemma_same_table,
    lemma_shield, lemma_shielded_rank, lemma_taken_on, open_values, ordering_of, reads_column,
    shielded, stays, taken_on, values_set,
};
use super::{Keys, Known, Making};
use crate::form::Plan;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
#[cfg(verus_keep_ghost)]
use crate::made::nodes::says_order;
#[cfg(verus_keep_ghost)]
use crate::made::{lemma_json, listed, members_of, open_json};
#[cfg(verus_keep_ghost)]
use crate::told::rows::directions;
#[cfg(verus_keep_ghost)]
use crate::told::{plans::ground, worth};
#[cfg(verus_keep_ghost)]
use opentide_mir::json;
#[cfg(verus_keep_ghost)]
use opentide_semantics::demand::read_from;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Scope, taken};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Value, lemma_one_is_settled, one, over};
use vstd::prelude::*;

/// Whether a list has a name.
#[verus_spec(r =>
    ensures
        r == exists|k: int| 0 <= k < names@.len() && (#[trigger] names@[k])@ == name@,
)]
pub(super) fn has(names: &[String], name: &str) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= names@.len(),
            forall|k: int| 0 <= k < i ==> (#[trigger] names@[k])@ != name@,
        decreases names@.len() - i,
    ))]
    while i < names.len() {
        if names[i].as_str() == name {
            return true;
        }
        i += 1;
    }
    false
}

/// Whether a name is read from one of some columns: it is one of them, or one followed by a
/// `.` and more.
#[verus_spec(r =>
    ensures
        r == exists|i: int| 0 <= i < names@.len() && read_from(name@, (#[trigger] names@[i])@),
)]
fn read_by(names: &[String], name: &str) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= names@.len(),
            forall|k: int| 0 <= k < i ==> !read_from(name@, (#[trigger] names@[k])@),
        decreases names@.len() - i,
    ))]
    while i < names.len() {
        if is_read_from(name, names[i].as_str()) {
            return true;
        }
        i += 1;
    }
    false
}

/// Whether a name is that of a column, or that followed by a `.` and more.
#[verus_spec(r =>
    ensures
        r == read_from(name@, column@),
)]
fn is_read_from(name: &str, column: &str) -> bool {
    let (long, short) = (name.unicode_len(), column.unicode_len());
    if name == column {
        return true;
    }
    if short == 0 || long <= short || name.get_char(short) != '.' {
        return false;
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= short,
            short == column@.len(),
            short < name@.len(),
            forall|k: int| 0 <= k < i ==> name@[k] == column@[k],
        decreases short - i,
    ))]
    while i < short {
        if name.get_char(i) != column.get_char(i) {
            proof! { assert(name@.take(short as int)[i as int] != column@[i as int]); }
            return false;
        }
        i += 1;
    }
    proof! { assert(name@.take(short as int) =~= column@); }
    true
}

/// A name of the lowering's is read from no column of a query's.
#[cfg(verus_keep_ghost)]
verus! {

proof fn lemma_own_unread(name: Seq<char>, column: Seq<char>)
    requires
        name.len() > 0 && name[0] == '$',
        column.len() > 0 && column[0] != '$',
    ensures
        !read_from(name, column),
{
    if read_from(name, column) && column.len() < name.len() {
        assert(name.take(column.len() as int)[0] == name[0]);
    }
}

} // verus!

/// Whether a column is one of the module's own, which no command writes over.
#[verus_spec(r =>
    ensures
        r == (name@.len() > 0 && name@[0] == '$'),
)]
fn hidden(name: &str) -> bool {
    !name.is_empty() && name.get_char(0) == '$'
}

/// How many values a value holds.
// unproved(no-promise): it only bounds what is written twice, and any bound keeps the
// meaning; that it ends is proved
#[verus_spec]
pub(super) fn size(of: &Json) -> usize {
    let mut count: usize = 0;
    let mut open = vec![of];
    proof! {
        reveal_with_fuel(open_values, 2);
        assert(open@.drop_last() =~= Seq::<&Json>::empty());
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(decreases open_values(open@),))]
    while let Some(next) = open.pop() {
        proof_decl! { let ghost rest = open@; }
        proof! { assert(rest.push(next).drop_last() =~= rest); }
        count = count.saturating_add(1);
        match &next.kind {
            opentide_mir::Kind::List(items) => {
                let mut i = 0;
                proof! {
                    lemma_json(*next);
                    assert(json(*next)->List_0.take(0) =~= Seq::empty());
                }
                #[cfg_attr(verus_keep_ghost, verus_spec(
                    invariant
                        i <= items@.len(),
                        json(*next) == listed(items@),
                        open_values(open@) == open_values(rest)
                            + in_items(json(*next)->List_0.take(i as int)),
                    decreases items@.len() - i,
                ))]
                while i < items.len() {
                    proof_decl! { let ghost before = open@; }
                    open.push(&items[i]);
                    i += 1;
                    proof! {
                        assert(open@.drop_last() =~= before);
                        assert(json(*next)->List_0.take(i as int).drop_last()
                            =~= json(*next)->List_0.take(i - 1));
                    }
                }
                proof! { assert(json(*next)->List_0.take(i as int) =~= json(*next)->List_0); }
            }
            opentide_mir::Kind::Object(members) => {
                let mut i = 0;
                proof! {
                    lemma_json(*next);
                    assert(json(*next)->Object_0.take(0) =~= Seq::empty());
                }
                #[cfg_attr(verus_keep_ghost, verus_spec(
                    invariant
                        i <= members@.len(),
                        json(*next) == formal::Json::Object(members_of(members@)),
                        open_values(open@) == open_values(rest)
                            + in_members(json(*next)->Object_0.take(i as int)),
                    decreases members@.len() - i,
                ))]
                while i < members.len() {
                    proof_decl! { let ghost before = open@; }
                    open.push(&members[i].1);
                    i += 1;
                    proof! {
                        assert(open@.drop_last() =~= before);
                        assert(json(*next)->Object_0.take(i as int).drop_last()
                            =~= json(*next)->Object_0.take(i - 1));
                    }
                }
                proof! { assert(json(*next)->Object_0.take(i as int) =~= json(*next)->Object_0); }
            }
            _ => {}
        }
    }
    count
}

/// A name of the module's own with a number after it.
// unproved(library): how a number is written is the standard library's
#[verus_verify(external_body)]
#[verus_spec(r => ensures r@ == nth_name(what@, n as nat))]
pub(super) fn numbered(what: &str, n: usize) -> String {
    format!("{what}{n}")
}

#[verus_verify]
impl Making<'_, '_> {
    /// What a key of an order is: a text ignores letter case.
    #[verus_spec(r =>
        ensures
            forall|w: World, here: Scope, v: Value|
                carries(w, names_of(*self)) && #[trigger] worth(w, of, here, v)
                 ==> #[trigger] worth(
                    w,
                    r,
                    here,
                    rank_value(hunted(ground(w), hunting(*self)), kind, v),
                ),
    )]
    pub(super) fn sort_term(&self, of: Term, kind: Option<Kind>, at: ByteSpan) -> Term {
        if matches!(kind, Some(Kind::Number | Kind::Time | Kind::Bool)) {
            return of;
        }
        proof_decl! { let ghost given = of; }
        let why = self.session.unknown("case-mapping");
        proof! {
            assert forall|w: World| #[trigger] carries(w, names_of(*self)) implies why.name()
                == "powerquery:case-mapping"@ by {
                assert((names_of(*self).given)(ground(w)));
                reveal_strlit("powerquery");
                reveal_strlit("case-mapping");
                reveal_strlit("powerquery:case-mapping");
                assert(why.name() =~= "powerquery:case-mapping"@);
            }
        }
        let case = Choice::open(&why, Case::Simple, Case::Full);
        if matches!(kind, Some(Kind::Text)) {
            let args = vec![of];
            proof! { assert(args@ =~= seq![given]); }
            let call = Term::call("lower", args);
            proof_decl! { let ghost first = call.formal(); }
            let made = call.with("case", case);
            proof_decl! { let ghost bare = made.formal(); }
            let r = self.term_at(made, at);
            proof! {
                assert forall|w: World, here: Scope, v: Value|
                    carries(w, names_of(*self)) && #[trigger] worth(w, given, here, v)
                implies #[trigger] worth(
                    w,
                    r,
                    here,
                    rank_value(hunted(ground(w), hunting(*self)), kind, v),
                ) by {
                    lemma_ranked(hunted(ground(w), hunting(*self)), w, kind, v);
                    lemma_lowered(w, here, r, first, bare, given, why, v);
                }
            }
            return r;
        }
        let one = vec![of.again()];
        proof_decl! { let ghost seen = one@[0]; }
        proof! { assert(one@ =~= seq![seen]); }
        let typed = Term::call("type_of", one);
        proof_decl! { let ghost typed_bare = typed.formal(); }
        let read = self.term_at(typed, at);
        let word = Term::constant(Constant::Text("string".to_owned()));
        proof_decl! { let ghost word_bare = word.formal(); }
        let string = self.term_at(word, at);
        proof_decl! { let ghost (read_term, string_term) = (read, string); }
        let values = vec![string];
        proof! { assert(values@ =~= seq![string_term]); }
        let text = Predicate::test(read, Op::Eq(None), values, Truth::False);
        proof_decl! { let ghost test = text; }
        let text = self.pred_at(text, at);
        let other = vec![of.again()];
        proof_decl! { let ghost again = other@[0]; }
        proof! { assert(other@ =~= seq![again]); }
        let call = Term::call("lower", other);
        proof_decl! { let ghost first = call.formal(); }
        let made = call.with("case", case);
        proof_decl! { let ghost bare = made.formal(); }
        let lower = self.term_at(made, at);
        proof_decl! { let ghost (texts, lowered) = (text, lower); }
        let cases = vec![(text, lower)];
        proof! { assert(cases@ =~= seq![(texts, lowered)]); }
        let made = Term::choose(cases, Some(of));
        proof_decl! { let ghost chosen = made.formal(); }
        let r = self.term_at(made, at);
        proof! {
            assert forall|w: World, here: Scope, v: Value|
                carries(w, names_of(*self)) && #[trigger] worth(w, given, here, v)
            implies #[trigger] worth(
                w,
                r,
                here,
                rank_value(hunted(ground(w), hunting(*self)), kind, v),
            ) by {
                assert(worth(w, seen, here, v));
                assert(worth(w, again, here, v));
                lemma_is_text(
                    w,
                    here,
                    seen,
                    read_term,
                    typed_bare,
                    string_term,
                    word_bare,
                    test,
                    texts,
                    v,
                );
                if v is Str {
                    lemma_ranked(hunted(ground(w), hunting(*self)), w, kind, v);
                    lemma_lowered(w, here, lowered, first, bare, again, why, v);
                }
                lemma_either(w, here, r, chosen, texts, lowered, given, v);
            }
        }
        r
    }

    /// An order over keys, a null's place in it being open for each direction by itself: a
    /// null may be the least of all values, the greatest, always first or always last.
    #[verus_spec(r =>
        ensures
            r.0@.len() == keys@.len(),
            forall|k: int| 0 <= k < keys@.len() ==> (#[trigger] r.0@[k]).0 == keys@[k].0
                && r.0@[k].1.formal() == keys@[k].1.formal(),
            forall|w: World, o: means::Choice<Seq<means::OrderKey>>|
                #![trigger carries(w, names_of(*self)), says_order(r.formal(), o)]
                carries(w, names_of(*self)) && says_order(r.formal(), o) ==> (
                o matches means::Choice::Set(ks) && directions(w.env, ks) == asked_ways(
                    hunted(ground(w), hunting(*self)),
                    keys@,
                )),
    )]
    pub(super) fn order_of(&self, keys: Vec<(Term, Dir)>) -> Order {
        proof_decl! { let ghost given = keys@; }
        let up = self.session.unknown("null-order");
        let down = self.session.unknown("null-order-descending");
        let mut made: Vec<(Term, Choice<Dir>, Choice<Place>)> = Vec::with_capacity(keys.len());
        #[cfg_attr(verus_keep_ghost, verus_spec(iter =>
            invariant
                iter.seq() == given,
                made@.len() == iter.index(),
                forall|k: int| 0 <= k < made@.len() ==> (#[trigger] made@[k]).0 == given[k].0
                    && made@[k].1.formal() == given[k].1.formal() && made@[k].2.formal()
                    == open_json(
                    if given[k].1 is Desc {
                        down
                    } else {
                        up
                    },
                    formal::Json::List(seq![Place::First.formal(), Place::Last.formal()]),
                ),
        ))]
        for (by, dir) in keys {
            let why = if matches!(dir, Dir::Desc) { &down } else { &up };
            let place = Choice::open(why, Place::First, Place::Last);
            made.push((by, Choice::of(dir), place));
        }
        let r = Order(made);
        proof! {
            assert forall|w: World, o: means::Choice<Seq<means::OrderKey>>|
                #![trigger carries(w, names_of(*self)), says_order(r.formal(), o)]
                carries(w, names_of(*self)) && says_order(r.formal(), o) implies (
                o matches means::Choice::Set(ks) && directions(w.env, ks) == asked_ways(
                    hunted(ground(w), hunting(*self)),
                    given,
                )) by {
                assert((names_of(*self).given)(ground(w)));
                reveal_strlit("powerquery");
                reveal_strlit("null-order");
                reveal_strlit("powerquery:null-order");
                assert(up.name() =~= "powerquery:null-order"@);
                reveal_strlit("null-order-descending");
                reveal_strlit("powerquery:null-order-descending");
                assert(down.name() =~= "powerquery:null-order-descending"@);
                lemma_open_order(r, up, down, given, hunted(ground(w), hunting(*self)), w.env, o);
            }
        }
        r
    }

    /// The order of a table whose keys are columns. The page shows the null of a
    /// `group` before its other keys; no page places it in a `sort`.
    #[verus_spec(r =>
        ensures
            known.keys is Columns ==> orders(r, names_of(*self), hunting(*self), knows(*known)),
    )]
    pub(super) fn order(&self, known: &Known, at: ByteSpan) -> Order {
        let Keys::Columns(columns) = &known.keys else {
            return Order::default();
        };
        let mut keys: Vec<(Term, Dir)> = Vec::with_capacity(columns.len());
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= columns@.len(),
                keys@.len() == i,
                forall|k: int| 0 <= k < i ==> (#[trigger] keys@[k]).1 == columns@[k].1
                    && reads_column(keys@[k].0, columns@[k].0@),
            decreases columns@.len() - i,
        ))]
        while i < columns.len() {
            let field = Term::field(&columns[i].0, None);
            proof_decl! { let ghost bare = field.formal(); }
            let read = self.term_at(field, at);
            proof! { lemma_field_read(read, bare, columns@[i as int].0@); }
            keys.push((read, columns[i].1));
            i += 1;
        }
        proof_decl! { let ghost (given, k) = (keys@, knows(*known)); }
        let r = if known.sorted {
            self.order_of(keys)
        } else {
            let mut made: Vec<(Term, Choice<Dir>, Choice<Place>)> = Vec::with_capacity(keys.len());
            #[cfg_attr(verus_keep_ghost, verus_spec(iter =>
                invariant
                    iter.seq() == given,
                    made@.len() == iter.index(),
                    forall|k: int| 0 <= k < made@.len() ==> (#[trigger] made@[k]).0 == given[k].0
                        && made@[k].1.formal() == given[k].1.formal() && made@[k].2.formal()
                        == Place::First.formal(),
            ))]
            for (by, dir) in keys {
                made.push((by, Choice::of(dir), Choice::of(Place::First)));
            }
            Order(made)
        };
        proof! {
            let names = names_of(*self);
            let of = hunting(*self);
            assert forall|w: World, here: Scope, n: int|
                carries(w, names) && 0 <= n < r.0@.len() implies #[trigger] worth(
                w,
                r.0@[n].0,
                here,
                rank_of(hunted(ground(w), of), k, here.row)[n],
            ) by {
                assert(reads_column(given[n].0, columns@[n].0@));
            }
            assert forall|w: World, o: means::Choice<Seq<means::OrderKey>>|
                #![trigger carries(w, names), says_order(r.formal(), o)]
                carries(w, names) && says_order(r.formal(), o) implies (
                o matches means::Choice::Set(ks) && directions(w.env, ks) == ways_of(
                    hunted(ground(w), of),
                    k,
                )) by {
                let s = hunted(ground(w), of);
                if known.sorted {
                    assert(asked_ways(s, given) =~= ways_of(s, k));
                } else {
                    lemma_first_order(r, w.env, o);
                    let ks = o->Set_0;
                    assert forall|n: int| 0 <= n < ks.len() implies #[trigger] directions(
                        w.env,
                        ks,
                    )[n] == ways_of(s, k)[n] by {
                        lemma_directed(r, w.env, o, n, given[n].1);
                    }
                    assert(directions(w.env, ks) =~= ways_of(s, k));
                }
            }
        }
        r
    }

    /// Writes the keys of a `group` as columns of their own, where a command needs
    /// the order that they are.
    #[verus_spec(r =>
        requires
            neat(knows(*old(known))),
        ensures
            final(known).keys is Columns,
            neat(knows(*final(known))),
            knows(*final(known)) == put_in_order(knows(*old(known))),
            forall|terms: Seq<Term>|
                #[trigger] makes(r.formal(), plan.formal(), names_of(*self), terms,
                puts_beside(hunting(*self), knows(*old(known)), knows(*final(known)))),
    )]
    #[expect(clippy::too_many_lines, reason = "most of the lines are its proof")]
    pub(super) fn ordered(&self, plan: Plan, known: &mut Known, at: ByteSpan) -> Plan {
        proof_decl! {
            let ghost (from, k, names, of) =
                (plan.formal(), knows(*known), names_of(*self), hunting(*self));
        }
        let Keys::Grouped(keys) = &known.keys else {
            proof! { lemma_same_table(from, names, of, k, k); }
            return plan;
        };
        proof_decl! { let ghost given = keys@; }
        let mut set: Vec<(String, Term)> = Vec::with_capacity(keys.len());
        let mut columns: Vec<(String, Dir)> = Vec::with_capacity(keys.len());
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= keys@.len(),
                keys@ == given,
                names == names_of(*self),
                of == hunting(*self),
                set@.len() == i,
                columns@.len() == i,
                forall|n: int| 0 <= n < i ==> (#[trigger] set@[n]).0@ == nth_name(
                    "$order"@,
                    n as nat,
                ),
                forall|n: int| 0 <= n < i ==> (#[trigger] columns@[n]).0@ == nth_name(
                    "$order"@,
                    n as nat,
                ) && columns@[n].1 == Dir::Asc,
                forall|w: World, here: Scope, n: int|
                    carries(w, names) && 0 <= n < i ==> #[trigger] worth(
                        w,
                        set@[n].1,
                        here,
                        rank_value(
                            hunted(ground(w), of),
                            given[n].1,
                            one(cell(here.row, given[n].0@)),
                        ),
                    ),
            decreases keys@.len() - i,
        ))]
        while i < keys.len() {
            let name = numbered("$order", i);
            let field = Term::field(&keys[i].0, None);
            proof_decl! { let ghost bare = field.formal(); }
            let read = self.term_at(field, at);
            proof_decl! { let ghost seen = read; }
            proof! { lemma_field_read(read, bare, given[i as int].0@); }
            let key = self.sort_term(read, keys[i].1, at);
            proof! {
                assert forall|w: World, here: Scope| carries(w, names) implies #[trigger] worth(
                    w,
                    key,
                    here,
                    rank_value(
                        hunted(ground(w), of),
                        given[i as int].1,
                        one(cell(here.row, given[i as int].0@)),
                    ),
                ) by {
                    assert(worth(w, seen, here, one(cell(here.row, given[i as int].0@))));
                }
            }
            set.push((name.clone(), key));
            columns.push((name, Dir::Asc));
            i += 1;
        }
        known.keys = Keys::Columns(columns);
        proof_decl! { let ghost (l, sets) = (knows(*known), set@); }
        proof! {
            assert(l.keys->By_0 =~= put_in_order(k).keys->By_0);
            assert forall|n: int| 0 <= n < l.keys->By_0.len() implies neat_key(
                #[trigger] l.keys->By_0[n].0,
                n,
            ) by {
                lemma_made_name("$order"@, n as nat);
            }
        }
        if set.is_empty() {
            proof! { lemma_same_table(from, names, of, k, l); }
            return plan;
        }
        let made = plan.map(set);
        proof_decl! { let ghost bare = made.formal(); }
        let r = made.at(self.session.place(at), self.session.via());
        proof! {
            let values = |w: World, row: Record|
                Seq::new(
                    given.len(),
                    |n: int|
                        rank_value(hunted(ground(w), of), given[n].1, one(cell(row, given[n].0@))),
                );
            assert forall|n: int| 0 <= n < sets.len() implies is_ours((#[trigger] sets[n]).0@) by {
                lemma_made_name("$order"@, n as nat);
            }
            assert forall|w: World, row: Record| #[trigger] carries(w, names) implies rank_of(
                hunted(ground(w), of),
                l,
                #[trigger] over(row, values_set(sets, values(w, row))),
            ) == rank_of(hunted(ground(w), of), k, row) by {
                let s = hunted(ground(w), of);
                let more = values_set(sets, values(w, row));
                assert forall|n: int| 0 <= n < given.len() implies #[trigger] rank_of(
                    s,
                    l,
                    over(row, more),
                )[n] == rank_of(s, k, row)[n] by {
                    assert forall|m: int| 0 <= m < more.len() && m != n implies (
                    #[trigger] more[m]).0 != more[n].0 by {
                        if more[m].0 == more[n].0 {
                            lemma_nth_alone("$order"@, m as nat, n as nat);
                        }
                    }
                    lemma_cell_set(row, more, n);
                    lemma_rank_settled(s, given[n].1, cell(row, given[n].0@));
                }
                assert(rank_of(s, l, over(row, more)) =~= rank_of(s, k, row));
            }
            assert forall|s: Hunted| #[trigger] ways_of(s, l) == ways_of(s, k) by {
                assert(ways_of(s, l) =~= ways_of(s, k));
            }
            lemma_map_beside(r.formal(), bare, from, names, of, k, l, sets, values);
        }
        r
    }

    /// Keeps the order as it is where a command writes over a column that it reads.
    #[verus_spec(r =>
        requires
            neat(knows(*old(known))),
            forall|i: int| 0 <= i < names@.len() ==> is_plain((#[trigger] names@[i])@),
        ensures
            neat(knows(*final(known))),
            knows(*final(known)) == (Knows {
                keys: knows(*final(known)).keys,
                ..knows(*old(known))
            }),
            keeps_order(knows(*final(known)), names@),
            forall|terms: Seq<Term>|
                #[trigger] makes(r.formal(), plan.formal(), names_of(*self), terms,
                puts_beside(hunting(*self), knows(*old(known)), knows(*final(known)))),
    )]
    #[expect(clippy::too_many_lines, reason = "most of the lines are its proof")]
    pub(super) fn shield(
        &self,
        plan: Plan,
        known: &mut Known,
        names: &[String],
        at: ByteSpan,
    ) -> Plan {
        proof_decl! {
            let ghost (from, k, plans, of) =
                (plan.formal(), knows(*known), names_of(*self), hunting(*self));
        }
        let mut read = false;
        match &known.keys {
            Keys::Grouped(keys) => {
                let mut i = 0;
                #[cfg_attr(verus_keep_ghost, verus_spec(
                    invariant
                        i <= keys@.len(),
                        !read ==> forall|n: int, m: int|
                            0 <= n < i && 0 <= m < names@.len() ==> !read_from((#[trigger] keys@[
                            n]).0@, (#[trigger] names@[m])@),
                    decreases keys@.len() - i,
                ))]
                while i < keys.len() {
                    read = read || read_by(names, &keys[i].0);
                    i += 1;
                }
                if read {
                    let r = self.ordered(plan, known, at);
                    proof! {
                        let now = knows(*known).keys->By_0;
                        assert forall|n: int, m: int|
                            0 <= n < now.len() && 0 <= m < names@.len() implies !read_from((
                        #[trigger] now[n]).0, (#[trigger] names@[m])@) by {
                            reveal_strlit("$order");
                            assert(now[n].0[0] == '$');
                            assert(is_plain(names@[m]@));
                            lemma_own_unread(now[n].0, names@[m]@);
                        }
                    }
                    return r;
                }
                proof! { lemma_same_table(from, plans, of, k, k); }
                plan
            }
            Keys::Columns(columns) => {
                let mut set: Vec<(String, Term)> = Vec::new();
                let mut kept: Vec<(String, Dir)> = Vec::with_capacity(columns.len());
                let mut i = 0;
                proof_decl! {
                    let ghost given = columns@;
                    let ghost mut copied = Seq::<int>::empty();
                }
                #[cfg_attr(verus_keep_ghost, verus_spec(
                    invariant
                        i <= columns@.len(),
                        columns@ == given,
                        plans == names_of(*self),
                        kept@.len() == i,
                        copied.len() == set@.len(),
                        read == (set@.len() > 0),
                        forall|m: int|
                            #![trigger copied[m]]
                            #![trigger set@[m]]
                            0 <= m < set@.len() ==> 0 <= copied[m] < i && set@[m].0@ == nth_name(
                                "$keep"@,
                                copied[m] as nat,
                            ),
                        forall|a: int, b: int| 0 <= a < b < set@.len() ==> #[trigger] copied[a]
                            < #[trigger] copied[b],
                        forall|w: World, here: Scope, m: int|
                            0 <= m < set@.len() ==> #[trigger] worth(
                            w,
                            set@[m].1,
                            here,
                            one(cell(here.row, given[copied[m]].0@)),
                        ),
                        forall|n: int| 0 <= n < i ==> #[trigger] shielded(
                            given,
                            names@,
                            kept@,
                            copied,
                            n,
                        ),
                    decreases columns@.len() - i,
                ))]
                while i < columns.len() {
                    let (name, dir) = (&columns[i].0, columns[i].1);
                    proof_decl! { let ghost (before, were, sets) = (kept@, copied, set@); }
                    if !hidden(name) && read_by(names, name) {
                        let copy = numbered("$keep", i);
                        let field = Term::field(name, None);
                        proof_decl! { let ghost bare = field.formal(); }
                        let of = self.term_at(field, at);
                        proof! { lemma_field_read(of, bare, given[i as int].0@); }
                        set.push((copy.clone(), of));
                        kept.push((copy, dir));
                        read = true;
                        proof! {
                            copied = copied.push(i as int);
                            assert(copied =~= were.push(i as int));
                            assert(set@ =~= sets.push((copy, set@.last().1)));
                        }
                    } else {
                        kept.push((name.clone(), dir));
                    }
                    proof! {
                        assert forall|m: int| 0 <= m < were.len() implies 0 <= #[trigger] were[m]
                            < i by {
                            assert(copied[m] == were[m]);
                        }
                        assert forall|n: int| 0 <= n < i + 1 implies #[trigger] shielded(
                            given,
                            names@,
                            kept@,
                            copied,
                            n,
                        ) by {
                            if n < i {
                                assert(shielded(given, names@, before, were, n));
                                assert(kept@[n] == before[n]);
                                assert(copied.contains(n) <==> were.contains(n)) by {
                                    if were.contains(n) {
                                        let m = choose|m: int| 0 <= m < were.len() && were[m] == n;
                                        assert(copied[m] == n);
                                    }
                                    if copied.contains(n) {
                                        let m = choose|m: int|
                                            0 <= m < copied.len() && copied[m] == n;
                                        assert(m < were.len());
                                        assert(were[m] == n);
                                    }
                                }
                            } else if copied.len() > were.len() {
                                assert(copied[were.len() as int] == n);
                            } else {
                                assert(!copied.contains(n)) by {
                                    if copied.contains(n) {
                                        let m = choose|m: int|
                                            0 <= m < copied.len() && copied[m] == n;
                                        assert(were[m] < i);
                                    }
                                }
                            }
                        }
                    }
                    i += 1;
                }
                proof! {
                    assert forall|n: int, m: int|
                        0 <= n < given.len() && 0 <= m < names@.len() implies !read_from((
                    #[trigger] kept@[n]).0@, (#[trigger] names@[m])@) by {
                        assert(shielded(given, names@, kept@, copied, n));
                        assert(is_plain(names@[m]@));
                        if copied.contains(n) {
                            reveal_strlit("$keep");
                            assert(kept@[n].0@[0] == '$');
                            lemma_own_unread(kept@[n].0@, names@[m]@);
                        } else if given[n].0@.len() > 0 && given[n].0@[0] == '$' {
                            lemma_own_unread(kept@[n].0@, names@[m]@);
                        }
                    }
                }
                if !read {
                    proof! {
                        assert forall|n: int, m: int|
                            0 <= n < given.len() && 0 <= m < names@.len() implies !read_from((
                        #[trigger] given[n]).0@, (#[trigger] names@[m])@) by {
                            assert(shielded(given, names@, kept@, copied, n));
                            assert(!copied.contains(n));
                            assert(!read_from(kept@[n].0@, names@[m]@));
                        }
                        lemma_same_table(from, plans, of, k, k);
                    }
                    return plan;
                }
                known.keys = Keys::Columns(kept);
                proof_decl! { let ghost (l, sets, now) = (knows(*known), set@, kept@); }
                let made = plan.map(set);
                proof_decl! { let ghost bare = made.formal(); }
                let r = made.at(self.session.place(at), self.session.via());
                proof! {
                    lemma_shield(k, l, given, names@, now, copied, sets);
                    let values = |w: World, row: Record|
                        Seq::new(copied.len(), |m: int| one(cell(row, given[copied[m]].0@)));
                    assert forall|w: World, row: Record|
                        #[trigger] carries(w, plans) implies rank_of(
                        hunted(ground(w), of),
                        l,
                        #[trigger] over(row, values_set(sets, values(w, row))),
                    ) == rank_of(hunted(ground(w), of), k, row) by {
                        lemma_shielded_rank(
                            hunted(ground(w), of),
                            k,
                            l,
                            given,
                            names@,
                            now,
                            copied,
                            sets,
                            row,
                        );
                    }
                    assert forall|s: Hunted| #[trigger] ways_of(s, l) == ways_of(s, k) by {
                        assert forall|n: int| 0 <= n < given.len() implies #[trigger] ways_of(
                            s,
                            l,
                        )[n]
                            == ways_of(s, k)[n] by {
                            assert(shielded(given, names@, now, copied, n));
                        }
                        assert(ways_of(s, l) =~= ways_of(s, k));
                    }
                    assert forall|m: int| 0 <= m < sets.len() implies is_ours(
                        (#[trigger] sets[m]).0@,
                    ) by {
                        assert(0 <= copied[m]);
                        lemma_made_name("$keep"@, copied[m] as nat);
                    }
                    assert forall|w: World, here: Scope, m: int|
                        carries(w, plans) && 0 <= m < sets.len() implies #[trigger] worth(
                        w,
                        sets[m].1,
                        here,
                        values(w, here.row)[m],
                    ) by {}
                    lemma_map_beside(r.formal(), bare, from, plans, of, k, l, sets, values);
                }
                r
            }
        }
    }

    /// The columns of the order, for a command that keeps no other ones: those of
    /// the module's own are kept, and the others are set to one.
    #[verus_spec(
        requires
            neat(knows(*known)),
        ensures
            old(set)@.len() <= final(set)@.len(),
            final(set)@.take(old(set)@.len() as int) == old(set)@,
            old(keep)@.len() <= final(keep)@.len(),
            final(keep)@.take(old(keep)@.len() as int) == old(keep)@,
            carried_into(
                names_of(*self),
                hunting(*self),
                knows(*known),
                final(set)@.skip(old(set)@.len() as int),
                final(keep)@.skip(old(keep)@.len() as int),
            ),
    )]
    #[expect(clippy::too_many_lines, reason = "most of the lines are its proof")]
    pub(super) fn carried(
        &self,
        known: &Known,
        set: &mut Vec<(String, Term)>,
        keep: &mut Vec<String>,
        at: ByteSpan,
    ) {
        proof_decl! {
            let ghost (first, before) = (set@, keep@);
            let ghost (names, of, k) = (names_of(*self), hunting(*self), knows(*known));
            let ghost mut more = Seq::<(String, Term)>::empty();
            let ghost mut kept = Seq::<String>::empty();
            let ghost mut copied = Seq::<int>::empty();
        }
        proof! {
            assert(set@ =~= first + more);
            assert(keep@ =~= before + kept);
        }
        match &known.keys {
            Keys::Grouped(keys) => {
                let mut i = 0;
                proof_decl! { let ghost given = keys@; }
                #[cfg_attr(verus_keep_ghost, verus_spec(
                    invariant
                        i <= keys@.len(),
                        keys@ == given,
                        names == names_of(*self),
                        of == hunting(*self),
                        k.keys == Ordering::Grouped(
                            given.map_values(|x: (String, Option<Kind>)| (x.0@, x.1)),
                        ),
                        set@ == first + more,
                        keep@ == before,
                        more.len() == i,
                        forall|n: int| 0 <= n < i ==> (#[trigger] more[n]).0@ == nth_name(
                            "$keep"@,
                            n as nat,
                        ) && holds_key(names, of, k, more[n].1, n),
                    decreases keys@.len() - i,
                ))]
                while i < keys.len() {
                    let field = Term::field(&keys[i].0, None);
                    proof_decl! { let ghost bare = field.formal(); }
                    let read = self.term_at(field, at);
                    proof_decl! { let ghost seen = read; }
                    proof! { lemma_field_read(read, bare, given[i as int].0@); }
                    let name = numbered("$keep", i);
                    let key = self.sort_term(read, keys[i].1, at);
                    proof! {
                        assert forall|w: World, here: Scope|
                            carries(w, names) implies #[trigger] worth(
                            w,
                            key,
                            here,
                            rank_of(hunted(ground(w), of), k, here.row)[i as int],
                        ) by {
                            assert(worth(w, seen, here, one(cell(here.row, given[i as int].0@))));
                        }
                        more = more.push((name, key));
                    }
                    set.push((name, key));
                    i += 1;
                    proof! { assert(set@ =~= first + more); }
                }
                proof! {
                    assert(set@.skip(first.len() as int) =~= more);
                    assert(set@.take(first.len() as int) =~= first);
                    assert(keep@.skip(before.len() as int) =~= kept);
                    assert(keep@.take(before.len() as int) =~= before);
                    lemma_carried_group(names, of, k, more);
                }
            }
            Keys::Columns(columns) => {
                let mut i = 0;
                proof_decl! { let ghost given = columns@; }
                #[cfg_attr(verus_keep_ghost, verus_spec(
                    invariant
                        i <= columns@.len(),
                        columns@ == given,
                        names == names_of(*self),
                        of == hunting(*self),
                        neat(k),
                        k.keys == Ordering::By(
                            given.map_values(|x: (String, Dir)| (x.0@, x.1)),
                        ),
                        set@ == first + more,
                        keep@ == before + kept,
                        copied.len() == more.len(),
                        forall|m: int|
                            #![trigger copied[m]]
                            #![trigger more[m]]
                            0 <= m < more.len() ==> 0 <= copied[m] < i && !stays(k, copied[m])
                                && more[m].0@ == nth_name("$keep"@, copied[m] as nat)
                                && holds_key(names, of, k, more[m].1, copied[m]),
                        forall|a: int, b: int| 0 <= a < b < more.len() ==> #[trigger] copied[a]
                            < #[trigger] copied[b],
                        forall|j: int| 0 <= j < kept.len() ==> keeps_key(k, #[trigger] kept[j]),
                        forall|n: int| 0 <= n < i ==> #[trigger] taken_on(
                            k,
                            kept,
                            copied,
                            n,
                        ),
                    decreases columns@.len() - i,
                ))]
                while i < columns.len() {
                    let name = &columns[i].0;
                    proof_decl! { let ghost (were_kept, were) = (kept, copied); }
                    proof! {
                        assert(neat_key(k.keys->By_0[i as int].0, i as int));
                        lemma_hidden_ours(name@, i as int);
                    }
                    if hidden(name) {
                        let kept_name = name.clone();
                        proof! {
                            assert(stays(k, i as int));
                            assert(carried(k.keys)[i as int].0 == name@);
                            kept = kept.push(kept_name);
                        }
                        keep.push(kept_name);
                        proof! { assert(keep@ =~= before + kept); }
                    } else {
                        let field = Term::field(name, None);
                        proof_decl! { let ghost bare = field.formal(); }
                        let read = self.term_at(field, at);
                        proof! { lemma_field_read(read, bare, given[i as int].0@); }
                        let copy = numbered("$keep", i);
                        proof! {
                            assert(!stays(k, i as int));
                            assert forall|w: World, here: Scope|
                                carries(w, names) implies #[trigger] worth(
                                w,
                                read,
                                here,
                                rank_of(hunted(ground(w), of), k, here.row)[i as int],
                            ) by {
                                assert(reads_column(read, given[i as int].0@));
                            }
                            more = more.push((copy, read));
                            copied = copied.push(i as int);
                        }
                        set.push((copy, read));
                        proof! { assert(set@ =~= first + more); }
                    }
                    proof! {
                        assert forall|n: int| 0 <= n < i + 1 implies #[trigger] taken_on(
                            k,
                            kept,
                            copied,
                            n,
                        ) by {
                            if n < i {
                                assert(taken_on(k, were_kept, were, n));
                                lemma_taken_on(k, were_kept, were, kept, copied, n);
                            } else if stays(k, n) {
                                assert(kept[were_kept.len() as int]@ == carried(k.keys)[n].0);
                            } else {
                                assert(copied[were.len() as int] == n);
                            }
                        }
                    }
                    i += 1;
                }
                proof! {
                    assert(set@.skip(first.len() as int) =~= more);
                    assert(set@.take(first.len() as int) =~= first);
                    assert(keep@.skip(before.len() as int) =~= kept);
                    assert(keep@.take(before.len() as int) =~= before);
                    lemma_carried_columns(names, of, k, more, kept, copied);
                }
            }
        }
    }
}

/// The names that the order's columns have after a command that keeps no other
/// ones, as `Making::carried` sets them.
#[verus_spec(r =>
    requires
        *keys matches Keys::Columns(columns) ==> forall|n: int|
            0 <= n < columns@.len() ==> neat_key(
            (#[trigger] columns@[n]).0@,
            n,
        ),
    ensures
        r@.map_values(|k: (String, Dir)| (k.0@, k.1)) == carried(ordering_of(*keys)),
)]
pub(super) fn carried_keys(keys: &Keys) -> Vec<(String, Dir)> {
    let mut made: Vec<(String, Dir)> = Vec::new();
    match keys {
        Keys::Grouped(keys) => {
            let mut i = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    i <= keys@.len(),
                    made@.len() == i,
                    forall|n: int| 0 <= n < i ==> (#[trigger] made@[n]).0@ == nth_name(
                        "$keep"@,
                        n as nat,
                    ) && made@[n].1 == Dir::Asc,
                decreases keys@.len() - i,
            ))]
            while i < keys.len() {
                made.push((numbered("$keep", i), Dir::Asc));
                i += 1;
            }
        }
        Keys::Columns(columns) => {
            let mut i = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    i <= columns@.len(),
                    made@.len() == i,
                    forall|n: int| 0 <= n < columns@.len() ==> neat_key(
                        (#[trigger] columns@[n]).0@,
                        n,
                    ),
                    forall|n: int| 0 <= n < i ==> ((#[trigger] made@[n]).0@, made@[n].1) == (
                    if is_ours(
                        columns@[n].0@,
                    ) {
                        (columns@[n].0@, columns@[n].1)
                    } else {
                        (nth_name("$keep"@, n as nat), columns@[n].1)
                    }),
                decreases columns@.len() - i,
            ))]
            while i < columns.len() {
                let (name, dir) = (&columns[i].0, columns[i].1);
                proof! { lemma_hidden_ours(columns@[i as int].0@, i as int); }
                if hidden(name) {
                    made.push((name.clone(), dir));
                } else {
                    made.push((numbered("$keep", i), dir));
                }
                i += 1;
            }
        }
    }
    proof! {
        assert(made@.map_values(|k: (String, Dir)| (k.0@, k.1)) =~= carried(ordering_of(*keys)));
    }
    made
}
