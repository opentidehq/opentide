//! What a template is once it is filled: its keys, its lists and its parts that
//! have no hole.

use opentide_semantics::canonical::{get, has_key, member};
use opentide_semantics::form::{self, exactly, only};
use opentide_semantics::json as formal;
use vstd::prelude::*;

use super::{Spot, filled_items, filled_with, formals, from_on, tidy_at};
use crate::fill::{
    Given, Hole, breadth, count, count_to, filling, filling_items, hole_of, part, rest,
};
use crate::form::Value as _;
use crate::made::lemma_under;

verus! {

/// The members of an object with their values filled.
pub open spec fn filled_members(
    members: Seq<(Seq<char>, formal::Json)>,
    of: Seq<formal::Json>,
) -> Seq<(Seq<char>, formal::Json)> {
    Seq::new(members.len(), |i: int| (members[i].0, filled_with(members[i].1, of)))
}

/// What is under a key of the filled members is what was there, filled.
proof fn lemma_member_filled(
    members: Seq<(Seq<char>, formal::Json)>,
    of: Seq<formal::Json>,
    key: Seq<char>,
)
    ensures
        member(filled_members(members, of), key) == match member(members, key) {
            Some(v) => Some(filled_with(v, of)),
            None => None,
        },
    decreases members.len(),
{
    reveal_with_fuel(member, 2);
    if members.len() > 0 {
        assert(filled_members(members, of).drop_last() =~= filled_members(members.drop_last(), of));
        lemma_member_filled(members.drop_last(), of, key);
    }
}

/// An object that is filled has the keys it has, each with its value filled.
pub proof fn lemma_filled_object(t: formal::Json, of: Seq<formal::Json>)
    requires
        hole_of(t) is None,
        t is Object,
    ensures
        filled_with(t, of) == formal::Json::Object(filled_members(t->Object_0, of)),
        forall|key: Seq<char>| #[trigger]
            get(filled_with(t, of), key) == match get(t, key) {
                Some(v) => Some(filled_with(v, of)),
                None => None,
            },
        forall|keys: Seq<Seq<char>>| #[trigger]
            exactly(filled_with(t, of), keys) == exactly(t, keys),
{
    assert(filled_with(t, of)->Object_0 =~= filled_members(t->Object_0, of));
    assert forall|key: Seq<char>| #[trigger]
        get(filled_with(t, of), key) == match get(t, key) {
            Some(v) => Some(filled_with(v, of)),
            None => None,
        } by {
        lemma_member_filled(t->Object_0, of, key);
    }
    assert forall|keys: Seq<Seq<char>>| #[trigger]
        exactly(filled_with(t, of), keys) == exactly(t, keys) by {
        reveal(form::exactly);
        let made = filled_with(t, of)->Object_0;
        assert(made.len() == t->Object_0.len());
        assert forall|i: int| 0 <= i < made.len() implies (#[trigger] made[i]).0
            == t->Object_0[i].0 by {}
        assert forall|i: int| 0 <= i < made.len() implies (#[trigger] t->Object_0[i]).0
            == made[i].0 by {}
    }
}

/// Where a name is among the members.
pub proof fn lemma_member_at(members: Seq<(Seq<char>, formal::Json)>, key: Seq<char>) -> (i: int)
    requires
        member(members, key) is Some,
    ensures
        0 <= i < members.len(),
        members[i] == (key, member(members, key)->0),
    decreases members.len(),
{
    reveal_with_fuel(member, 1);
    if members.last().0 == key {
        members.len() - 1
    } else {
        lemma_member_at(members.drop_last(), key)
    }
}

/// A value without a hole has parts without one.
proof fn lemma_count_part(t: formal::Json, n: nat, i: int)
    requires
        0 <= i < n <= breadth(t),
        count_to(t, n) == 0,
    ensures
        count(part(t, i)) == 0,
    decreases n,
{
    reveal_with_fuel(count_to, 2);
    if i < n - 1 {
        lemma_count_part(t, (n - 1) as nat, i);
    }
}

/// What has no hole is filled with nothing.
pub proof fn lemma_clean(t: formal::Json, of: Seq<formal::Json>)
    requires
        count(t) == 0,
    ensures
        filled_with(t, of) == t,
    decreases t, 1nat,
{
    reveal_with_fuel(count, 1);
    assert(hole_of(t) is None);
    match t {
        formal::Json::List(items) => {
            lemma_clean_items(t, items.len(), of);
            assert(filled_with(t, of)->List_0 =~= items);
        },
        formal::Json::Object(members) => {
            let made = filled_with(t, of)->Object_0;
            assert(made.len() == members.len());
            assert forall|i: int| 0 <= i < members.len() implies #[trigger] made[i]
                == members[i] by {
                lemma_count_part(t, members.len(), i);
                lemma_clean(members[i].1, of);
            }
            assert(made =~= members);
        },
        _ => {},
    }
}

/// The same for the first items of a list.
proof fn lemma_clean_items(t: formal::Json, n: nat, of: Seq<formal::Json>)
    requires
        t is List,
        n <= t->List_0.len(),
        count_to(t, breadth(t)) == 0,
    ensures
        filled_items(t, n, of) == t->List_0.take(n as int),
    decreases t, 0nat, n,
{
    reveal_with_fuel(filled_items, 1);
    if n > 0 {
        lemma_clean_items(t, (n - 1) as nat, of);
        lemma_count_part(t, breadth(t), n - 1);
        let item = t->List_0[n - 1];
        assert(count(item) == 0);
        reveal_with_fuel(count, 1);
        assert(hole_of(item) is None);
        lemma_clean(item, of);
        assert(filled_items(t, n, of) =~= t->List_0.take(n as int));
    } else {
        assert(t->List_0.take(0) =~= Seq::empty());
    }
}

/// Where an item of a filled list comes from: an argument that `args` put
/// there, or an item of the template.
pub ghost enum Source {
    /// The argument with this number.
    Arg(int),
    /// The item with this number.
    Item(int),
}

/// Where each of the first items of a filled list comes from.
pub open spec fn sources(items: Seq<formal::Json>, n: nat, args: nat) -> Seq<Source>
    decreases n,
{
    if n == 0 || n > items.len() {
        Seq::empty()
    } else {
        sources(items, (n - 1) as nat, args) + match hole_of(items[n - 1]) {
            Some(Hole::Rest(from)) => Seq::new(
                if from < args {
                    (args - from) as nat
                } else {
                    0
                },
                |k: int| Source::Arg(from + k),
            ),
            _ => seq![Source::Item(n - 1)],
        }
    }
}

/// What is there from such a source.
pub open spec fn taken_from(
    source: Source,
    items: Seq<formal::Json>,
    of: Seq<formal::Json>,
) -> formal::Json {
    match source {
        Source::Arg(m) => of[m],
        Source::Item(i) => filled_with(items[i], of),
    }
}

/// Whether a source is an argument there is, or an item that is not `args`.
pub open spec fn is_source(source: Source, items: Seq<formal::Json>, args: nat) -> bool {
    match source {
        Source::Arg(m) => 0 <= m < args,
        Source::Item(i) => 0 <= i < items.len() && !(hole_of(items[i]) matches Some(Hole::Rest(_))),
    }
}

/// Each item of a filled list is what its source gives, whatever the arguments
/// are written as.
pub proof fn lemma_sources(t: formal::Json, n: nat, of: Seq<formal::Json>)
    requires
        t is List,
        n <= t->List_0.len(),
    ensures
        filled_items(t, n, of).len() == sources(t->List_0, n, of.len()).len(),
        forall|k: int|
            0 <= k < filled_items(t, n, of).len() ==> #[trigger] filled_items(t, n, of)[k]
                == taken_from(sources(t->List_0, n, of.len())[k], t->List_0, of),
        forall|k: int|
            0 <= k < sources(t->List_0, n, of.len()).len() ==> is_source(
                #[trigger] sources(t->List_0, n, of.len())[k],
                t->List_0,
                of.len(),
            ),
    decreases n,
{
    reveal_with_fuel(filled_items, 1);
    reveal_with_fuel(sources, 1);
    if n > 0 {
        lemma_sources(t, (n - 1) as nat, of);
        let items = t->List_0;
        let before = sources(items, (n - 1) as nat, of.len());
        let now = sources(items, n, of.len());
        let made = filled_items(t, n, of);
        assert forall|k: int| 0 <= k < made.len() implies #[trigger] made[k] == taken_from(
            now[k],
            items,
            of,
        ) by {
            if k < before.len() {
                assert(made[k] == filled_items(t, (n - 1) as nat, of)[k]);
                assert(now[k] == before[k]);
            }
        }
        assert forall|k: int| 0 <= k < now.len() implies is_source(
            #[trigger] now[k],
            items,
            of.len(),
        ) by {
            if k < before.len() {
                assert(now[k] == before[k]);
            }
        }
    }
}

/// A list without an `args` is filled item by item.
pub proof fn lemma_unspliced(t: formal::Json, n: nat, of: Seq<formal::Json>)
    requires
        t is List,
        n <= t->List_0.len(),
        forall|i: int|
            0 <= i < n ==> !(hole_of(#[trigger] t->List_0[i]) matches Some(Hole::Rest(_))),
    ensures
        filled_items(t, n, of) =~= Seq::new(n, |i: int| filled_with(t->List_0[i], of)),
    decreases n,
{
    reveal_with_fuel(filled_items, 1);
    if n > 0 {
        lemma_unspliced(t, (n - 1) as nat, of);
        assert(!(hole_of(t->List_0[n - 1]) matches Some(Hole::Rest(_))));
    }
}

/// Whether every hole asks for an argument as it is: `arg`, or `args` in a
/// list.
spec fn asks_terms(t: formal::Json) -> bool
    decreases t,
{
    match hole_of(t) {
        Some(hole) => hole is Term,
        None => match t {
            formal::Json::List(of) => forall|i: int|
                0 <= i < of.len() ==> (hole_of(#[trigger] of[i]) matches Some(Hole::Rest(_)))
                    || asks_terms(of[i]),
            formal::Json::Object(of) => forall|i: int|
                0 <= i < of.len() ==> asks_terms((#[trigger] of[i]).1),
            _ => true,
        },
    }
}

/// What has no hole asks for nothing else.
proof fn lemma_clean_asks(t: formal::Json)
    requires
        count(t) == 0,
    ensures
        asks_terms(t),
    decreases t,
{
    reveal_with_fuel(count, 1);
    assert(hole_of(t) is None);
    match t {
        formal::Json::List(of) => {
            assert forall|i: int| 0 <= i < of.len() implies (hole_of(#[trigger] of[i]) matches Some(
                Hole::Rest(_),
            )) || asks_terms(of[i]) by {
                lemma_count_part(t, of.len(), i);
                lemma_clean_asks(of[i]);
            }
        },
        formal::Json::Object(of) => {
            assert forall|i: int| 0 <= i < of.len() implies asks_terms((#[trigger] of[i]).1) by {
                lemma_count_part(t, of.len(), i);
                lemma_clean_asks(of[i].1);
            }
        },
        _ => {},
    }
}

/// A tidy part asks for nothing else.
proof fn lemma_tidy_asks(t: formal::Json, spot: Spot, bound: Seq<Seq<char>>)
    requires
        tidy_at(t, spot, bound),
    ensures
        asks_terms(t),
    decreases t,
{
    match spot {
        Spot::Fixed => lemma_clean_asks(t),
        Spot::Term | Spot::Pred => {
            if hole_of(t) is None {
                let of = t->Object_0;
                assert forall|i: int| 0 <= i < of.len() implies asks_terms(
                    (#[trigger] of[i]).1,
                ) by {
                    let found = if spot is Term {
                        super::term_shape(t)
                    } else {
                        super::pred_shape(t)
                    };
                    let shape = found->0;
                    lemma_tidy_asks(
                        of[i].1,
                        super::spot_of(shape, of[i].0),
                        super::inside(t, shape, of[i].0, bound),
                    );
                }
            }
        },
        Spot::Terms => {
            let of = t->List_0;
            assert forall|i: int| 0 <= i < of.len() implies (hole_of(#[trigger] of[i]) matches Some(
                Hole::Rest(_),
            )) || asks_terms(of[i]) by {
                if !(hole_of(of[i]) matches Some(Hole::Rest(_))) {
                    lemma_tidy_asks(of[i], Spot::Term, bound);
                }
            }
        },
        Spot::Preds => {
            let of = t->List_0;
            assert forall|i: int| 0 <= i < of.len() implies (hole_of(#[trigger] of[i]) matches Some(
                Hole::Rest(_),
            )) || asks_terms(of[i]) by {
                lemma_tidy_asks(of[i], Spot::Pred, bound);
            }
        },
        Spot::Cases => {
            let of = t->List_0;
            assert forall|i: int| 0 <= i < of.len() implies (hole_of(#[trigger] of[i]) matches Some(
                Hole::Rest(_),
            )) || asks_terms(of[i]) by {
                let pair = of[i]->List_0;
                lemma_tidy_asks(pair[0], Spot::Pred, bound);
                lemma_tidy_asks(pair[1], Spot::Term, bound);
                assert forall|k: int| 0 <= k < pair.len() implies (hole_of(
                    #[trigger] pair[k],
                ) matches Some(Hole::Rest(_))) || asks_terms(pair[k]) by {
                    assert(k == 0 || k == 1);
                }
                assert(asks_terms(of[i]));
            }
        },
    }
}

/// Where every hole asks for an argument as it is, a row is filled with what the
/// arguments are written as, and with nothing else of them.
proof fn lemma_asked(t: formal::Json, given: Seq<Given>)
    requires
        asks_terms(t),
    ensures
        filling(t, given) == filled_with(t, formals(given)),
    decreases t, 1nat,
{
    reveal_with_fuel(filling, 1);
    reveal_with_fuel(filled_with, 1);
    if hole_of(t) is None {
        match t {
            formal::Json::List(of) => {
                lemma_asked_items(t, of.len(), given);
            },
            formal::Json::Object(of) => {
                let made = filling(t, given)->Object_0;
                let named = filled_with(t, formals(given))->Object_0;
                assert(made.len() == named.len());
                assert forall|i: int| 0 <= i < made.len() implies #[trigger] made[i]
                    == named[i] by {
                    assert(asks_terms(of[i].1));
                    lemma_asked(of[i].1, given);
                }
                assert(made =~= named);
            },
            _ => {},
        }
    }
}

/// The same for the first items of a list.
proof fn lemma_asked_items(t: formal::Json, n: nat, given: Seq<Given>)
    requires
        t is List,
        n <= t->List_0.len(),
        asks_terms(t),
    ensures
        filling_items(t, n, given) == filled_items(t, n, formals(given)),
    decreases t, 0nat, n,
{
    reveal_with_fuel(filling_items, 1);
    reveal_with_fuel(filled_items, 1);
    if n > 0 {
        lemma_asked_items(t, (n - 1) as nat, given);
        let item = t->List_0[n - 1];
        match hole_of(item) {
            Some(Hole::Rest(from)) => {
                assert(rest(given, from as int) =~= from_on(formals(given), from as int));
            },
            _ => {
                assert(hole_of(t) is None);
                assert(asks_terms(item));
                lemma_asked(item, given);
            },
        }
    }
}

/// A tidy row is filled with what the arguments are written as.
pub proof fn lemma_filling(t: formal::Json, spot: Spot, bound: Seq<Seq<char>>, given: Seq<Given>)
    requires
        tidy_at(t, spot, bound),
    ensures
        filling(t, given) == filled_with(t, formals(given)),
{
    lemma_tidy_asks(t, spot, bound);
    lemma_asked(t, given);
}

} // verus!
