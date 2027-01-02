//! What a step after the rows of a query is as a node ([`After::over`]), and what the
//! definition reads that node as: how many rows it keeps of what, the columns it keeps, the
//! columns it leaves out.
//!
//! Only ghost code: a normal build has none of it.

use opentide_semantics::json as formal;
use opentide_semantics::kept_columns::{lemma_listed, lemma_over};
use opentide_semantics::module as means;
use opentide_semantics::nodes::staying;
use opentide_semantics::value::{Record, Text, Value, holds, place, value_at};
use opentide_semantics::{canonical::get, form};
use vstd::prelude::*;

use super::columns::reads;
use super::shows::lemma_stays;
use super::tail::After;
use crate::form::{Keys, Order, Term, Value as _};
use crate::made::nodes::{
    is_node, lemma_count, lemma_keep_says, lemma_map_says, lemma_order, lemma_write_says,
    order_key, says_order_key,
};
use crate::made::{dressed, each, each_pair, says_plan, says_term};
use crate::told::plans::lemma_node;
use crate::told::rows::set_on;
use crate::words::{KeepTies, ListKey, MissingKey, PastKeep};

verus! {

/// The members of a `keep` of the first `n` of each key, in an order.
pub(super) open spec fn keep_members(
    from: formal::Json,
    n: u32,
    per: Keys<Term>,
    order: Order,
) -> Seq<(Text, formal::Json)> {
    seq![("input"@, from), ("n"@, n.formal()), ("per"@, each(per.of()))] + per.options() + seq![
        ("order"@, order.formal()),
    ]
}

/// The members of a `map` that sets columns and names those that stay or that go.
pub(super) open spec fn map_members(
    from: formal::Json,
    set: Seq<(String, Term)>,
    what: Text,
    names: Seq<Text>,
) -> Seq<(Text, formal::Json)> {
    seq![("input"@, from), ("set"@, each_pair(set)), (what, listed_names(names))]
}

/// The members of a `map` that sets columns alone.
pub(super) open spec fn set_members(from: formal::Json, set: Seq<(String, Term)>) -> Seq<
    (Text, formal::Json),
> {
    seq![("input"@, from), ("set"@, each_pair(set))]
}

/// The members of a `write` to a table.
pub(super) open spec fn write_members(from: formal::Json, table: Text) -> Seq<
    (Text, formal::Json),
> {
    seq![("input"@, from), ("target"@, formal::Json::Str(table))]
}

/// Names as JSON.
pub(super) open spec fn listed_names(names: Seq<Text>) -> formal::Json {
    formal::Json::List(names.map_values(|name: Text| formal::Json::Str(name)))
}

/// The names of some columns.
pub(super) open spec fn names_of(set: Seq<(String, Term)>) -> Seq<Text> {
    set.map_values(|one: (String, Term)| one.0@)
}

/// The text of some names.
pub(super) open spec fn texts_of(names: Seq<String>) -> Seq<Text> {
    names.map_values(|name: String| name@)
}

/// Whether a plan is a node of this kind with these members, and where it is written.
pub(super) open spec fn is_step(
    j: formal::Json,
    node: Text,
    members: Seq<(Text, formal::Json)>,
) -> bool {
    exists|m: formal::Json| #[trigger] dressed(j, m) && is_node(m, node, members)
}

/// The name that a joined column is put aside under.
pub(super) open spec fn put_aside(name: Text) -> Text {
    "$joined."@ + name
}

/// Whether some columns are those of `set`, and behind them each joined column again under
/// the name that it is put aside under.
pub(super) open spec fn beside_set(
    wide: Seq<(String, Term)>,
    set: Seq<(String, Term)>,
    joined: Seq<Text>,
) -> bool {
    &&& wide.len() == set.len() + joined.len()
    &&& wide.take(set.len() as int) == set
    &&& forall|k: int|
        0 <= k < joined.len() ==> (#[trigger] wide[set.len() + k]).0@ == put_aside(joined[k])
            && reads(wide[set.len() + k].1, means::Term::Field(joined[k], None))
}

/// Whether some columns are each joined column, read from where it was put aside.
pub(super) open spec fn back_set(back: Seq<(String, Term)>, joined: Seq<Text>) -> bool {
    &&& back.len() == joined.len()
    &&& forall|k: int|
        0 <= k < joined.len() ==> (#[trigger] back[k]).0@ == joined[k] && reads(
            back[k].1,
            means::Term::Field(put_aside(joined[k]), None),
        )
}

/// The columns that are left out behind such a write: those of `set` that no join made, and
/// those put aside.
pub(super) open spec fn gone_beside(set: Seq<(String, Term)>, joined: Seq<Text>) -> Seq<Text> {
    names_of(set).filter(|name: Text| !joined.contains(name)) + joined.map_values(
        |name: Text| put_aside(name),
    )
}

/// Whether a plan sends the rows of another to a table that they were joined with: a `map`
/// that puts the joined columns aside, the `write`, a `map` that reads them back, and one
/// that leaves out what was set.
pub(super) open spec fn is_written_beside(
    j: formal::Json,
    from: formal::Json,
    table: Text,
    set: Seq<(String, Term)>,
    joined: Seq<Text>,
) -> bool {
    exists|
        wide: Seq<(String, Term)>,
        back: Seq<(String, Term)>,
        sets: formal::Json,
        sent: formal::Json,
        held: formal::Json,
    |
        {
            &&& beside_set(wide, set, joined)
            &&& back_set(back, joined)
            &&& #[trigger] is_step(sets, "map"@, set_members(from, wide))
            &&& #[trigger] is_step(sent, "write"@, write_members(sets, table))
            &&& #[trigger] is_step(held, "map"@, set_members(sent, back))
            &&& is_step(
                j,
                "map"@,
                map_members(held, Seq::empty(), "drop"@, gone_beside(set, joined)),
            )
        }
}

/// Whether a plan is a step over another. Of a box nothing is said.
pub(super) open spec fn is_over(j: formal::Json, step: After, from: formal::Json) -> bool {
    match step {
        After::Keep(n, per, order) => is_step(j, "keep"@, keep_members(from, n, per, order)),
        After::Select(set) => is_step(j, "map"@, map_members(from, set@, "keep"@, names_of(set@))),
        After::Unselect(names) => is_step(
            j,
            "map"@,
            map_members(from, Seq::empty(), "drop"@, texts_of(names@)),
        ),
        After::Write(table, set, joined) => if set@.len() == 0 {
            is_step(j, "write"@, write_members(from, table@))
        } else if joined@.len() != 0 {
            is_written_beside(j, from, table@, set@, texts_of(joined@))
        } else {
            exists|sets: formal::Json, sent: formal::Json|
                {
                    &&& #[trigger] is_step(sets, "map"@, set_members(from, set@))
                    &&& #[trigger] is_step(sent, "write"@, write_members(sets, table@))
                    &&& is_step(j, "map"@, map_members(sent, Seq::empty(), "drop"@, names_of(set@)))
                }
        },
        _ => true,
    }
}

/// Whether the keys of a `keep` are read with what is missing as a key of its own.
pub(super) open spec fn same_keys(per: Keys<Term>) -> bool {
    per.options() == if per.of().len() == 0 {
        Seq::<(Text, formal::Json)>::empty()
    } else {
        seq![("missing_key"@, MissingKey::Same.formal())]
    }
}

/// Each term of some keys is read as the one in its place.
pub(super) open spec fn keys_read(of: Seq<Term>, xs: Seq<means::Term>) -> bool {
    &&& xs.len() == of.len()
    &&& forall|k: int| 0 <= k < of.len() ==> says_term((#[trigger] of[k]).formal(), xs[k])
}

/// What a `keep` is read as: so many of the first rows of each key, whatever is tied.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_keep_read(
    j: formal::Json,
    from: formal::Json,
    n: u32,
    per: Keys<Term>,
    order: Order,
    p: means::Plan,
)
    requires
        is_step(j, "keep"@, keep_members(from, n, per, order)),
        says_plan(j, p),
        same_keys(per),
    ensures
        p matches means::Plan::Keep { input, n: count, per: by, order: o, ties, past } && {
            &&& says_plan(from, *input)
            &&& count == means::Choice::Set(n as nat)
            &&& keys_read(per.of(), by.terms)
            &&& by.missing matches Some(missing) ==> missing == means::Choice::Set(MissingKey::Same)
            &&& by.list == means::Choice::Set(ListKey::Whole)
            &&& ties == means::Choice::Set(KeepTies::Pick)
            &&& past == means::Choice::Set(PastKeep::Cut)
            &&& o is Set
            &&& o->Set_0.len() == order.0@.len()
            &&& forall|i: int|
                0 <= i < order.0@.len() ==> says_order_key(
                    order_key(order.0@[i]),
                    #[trigger] o->Set_0[i],
                )
        },
{
    reveal_strlit("node");
    reveal_strlit("input");
    reveal_strlit("n");
    reveal_strlit("per");
    reveal_strlit("order");
    reveal_strlit("ties");
    reveal_strlit("past");
    reveal_strlit("missing_key");
    reveal_strlit("list_key");
    let members = keep_members(from, n, per, order);
    let m = choose|m: formal::Json| #[trigger] dressed(j, m) && is_node(m, "keep"@, members);
    crate::made::lemma_dressed_plan(j, m, p);
    lemma_node(m, "keep"@, members);
    let last = members.len() - 1;
    assert(members[0].0 == "input"@ && members[1].0 == "n"@ && members[2].0 == "per"@);
    assert(members[last] == ("order"@, order.formal()));
    if per.of().len() > 0 {
        assert(members[3] == ("missing_key"@, MissingKey::Same.formal()));
    }
    lemma_keep_says(m, p);
    if let means::Plan::Keep { n: count, per: by, order: o, .. } = p {
        lemma_count(n, count);
        lemma_order(order, o);
        let terms = each(per.of())->List_0;
        assert forall|k: int| 0 <= k < per.of().len() implies says_term(
            (#[trigger] per.of()[k]).formal(),
            by.terms[k],
        ) by {
            assert(terms[k] == per.of()[k].formal());
        }
        if per.of().len() > 0 {
            crate::made::nodes::lemma_set(MissingKey::Same, by.missing->0);
        }
    }
}

/// Names are read as themselves.
proof fn lemma_names_read(names: Seq<Text>)
    ensures
        form::names(listed_names(names)) matches Some(of) ==> of == names,
{
    if let Some(of) = form::names(listed_names(names)) {
        assert(of =~= names);
    }
}

/// Each column that is set is read under its name.
pub(super) open spec fn sets_read(of: Seq<(String, Term)>, xs: Seq<(Text, means::Term)>) -> bool {
    &&& xs.len() == of.len()
    &&& forall|k: int|
        0 <= k < of.len() ==> (#[trigger] xs[k]).0 == of[k].0@ && says_term(
            of[k].1.formal(),
            xs[k].1,
        )
}

/// No column.
pub(super) open spec fn nothing() -> means::Naming {
    means::Naming { names: Seq::empty(), like: Seq::empty() }
}

/// These columns.
pub(super) open spec fn just(names: Seq<Text>) -> means::Naming {
    means::Naming { names, like: Seq::empty() }
}

/// What a `map` that keeps some columns is read as, or one that leaves some out.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_map_read(
    j: formal::Json,
    from: formal::Json,
    set: Seq<(String, Term)>,
    stay: bool,
    names: Seq<Text>,
    p: means::Plan,
)
    requires
        is_step(
            j,
            "map"@,
            map_members(
                from,
                set,
                if stay {
                    "keep"@
                } else {
                    "drop"@
                },
                names,
            ),
        ),
        says_plan(j, p),
    ensures
        p matches means::Plan::Map { input, set: xs, keep, drop } && {
            &&& says_plan(from, *input)
            &&& sets_read(set, xs)
            &&& keep == if stay {
                Some(just(names))
            } else {
                None
            }
            &&& drop == if stay {
                nothing()
            } else {
                just(names)
            }
        },
{
    reveal_strlit("node");
    reveal_strlit("input");
    reveal_strlit("set");
    reveal_strlit("keep");
    reveal_strlit("keep_like");
    reveal_strlit("drop");
    reveal_strlit("drop_like");
    let what = if stay {
        "keep"@
    } else {
        "drop"@
    };
    let members = map_members(from, set, what, names);
    let m = choose|m: formal::Json| #[trigger] dressed(j, m) && is_node(m, "map"@, members);
    crate::made::lemma_dressed_plan(j, m, p);
    lemma_node(m, "map"@, members);
    assert(members[0].0 == "input"@ && members[1].0 == "set"@ && members[2].0 == what);
    lemma_map_says(m, p);
    lemma_names_read(names);
    if let means::Plan::Map { set: xs, keep, drop, .. } = p {
        lemma_sets_read(set, xs);
        if stay {
            assert(keep->0.like =~= Seq::empty());
            assert(drop.names =~= Seq::empty());
        }
        assert(drop.like =~= Seq::empty());
    }
}

/// Columns with their terms are read one by one.
proof fn lemma_sets_read(set: Seq<(String, Term)>, xs: Seq<(Text, means::Term)>)
    requires
        crate::made::nodes::pairs_say(each_pair(set), xs),
    ensures
        sets_read(set, xs),
{
    let all = each_pair(set)->List_0;
    assert(all.len() == set.len());
    assert forall|k: int| 0 <= k < set.len() implies (#[trigger] xs[k]).0 == set[k].0@ && says_term(
        set[k].1.formal(),
        xs[k].1,
    ) by {
        assert(all[k] == crate::made::pair(set[k]));
    }
}

/// What a `map` that sets columns alone is read as.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_set_read(
    j: formal::Json,
    from: formal::Json,
    set: Seq<(String, Term)>,
    p: means::Plan,
)
    requires
        is_step(j, "map"@, set_members(from, set)),
        says_plan(j, p),
    ensures
        p matches means::Plan::Map { input, set: xs, keep, drop } && says_plan(from, *input)
            && sets_read(set, xs) && keep is None && drop == nothing(),
{
    reveal_strlit("node");
    reveal_strlit("input");
    reveal_strlit("set");
    reveal_strlit("keep");
    reveal_strlit("keep_like");
    reveal_strlit("drop");
    reveal_strlit("drop_like");
    let members = set_members(from, set);
    let m = choose|m: formal::Json| #[trigger] dressed(j, m) && is_node(m, "map"@, members);
    crate::made::lemma_dressed_plan(j, m, p);
    lemma_node(m, "map"@, members);
    assert(members[0].0 == "input"@ && members[1].0 == "set"@);
    lemma_map_says(m, p);
    if let means::Plan::Map { set: xs, drop, .. } = p {
        lemma_sets_read(set, xs);
        assert(drop.names =~= Seq::empty() && drop.like =~= Seq::empty());
    }
}

/// What a `write` is read as.
pub(super) proof fn lemma_write_read(
    j: formal::Json,
    from: formal::Json,
    table: Text,
    p: means::Plan,
)
    requires
        is_step(j, "write"@, write_members(from, table)),
        says_plan(j, p),
    ensures
        p matches means::Plan::Write { input, target } && says_plan(from, *input) && target
            == table,
{
    reveal_strlit("node");
    reveal_strlit("input");
    reveal_strlit("target");
    let members = write_members(from, table);
    let m = choose|m: formal::Json| #[trigger] dressed(j, m) && is_node(m, "write"@, members);
    crate::made::lemma_dressed_plan(j, m, p);
    lemma_node(m, "write"@, members);
    assert(members[0].0 == "input"@ && members[1].0 == "target"@);
    lemma_write_says(m, p);
}

/// What such a write is read as.
pub(super) proof fn lemma_beside_read(
    j: formal::Json,
    from: formal::Json,
    table: Text,
    set: Seq<(String, Term)>,
    joined: Seq<Text>,
    p: means::Plan,
)
    requires
        is_written_beside(j, from, table, set, joined),
        says_plan(j, p),
    ensures
        exists|wide: Seq<(String, Term)>, back: Seq<(String, Term)>|
            #![trigger beside_set(wide, set, joined), back_set(back, joined)]
            beside_set(wide, set, joined) && back_set(back, joined) && (p matches means::Plan::Map {
                input: held,
                set: none,
                keep: None,
                drop,
            } && none.len() == 0 && drop == just(gone_beside(set, joined)) && (
            *held matches means::Plan::Map { input: sent, set: xs, keep: None, drop: kept } && kept
                == nothing() && sets_read(back, xs) && (*sent matches means::Plan::Write {
                input: sets,
                target,
            } && target == table && (*sets matches means::Plan::Map {
                input,
                set: ys,
                keep: None,
                drop: put,
            } && put == nothing() && sets_read(wide, ys) && says_plan(from, *input))))),
{
    let (wide, back, sets, sent, held) = choose|
        wide: Seq<(String, Term)>,
        back: Seq<(String, Term)>,
        sets: formal::Json,
        sent: formal::Json,
        held: formal::Json,
    |
        {
            &&& beside_set(wide, set, joined)
            &&& back_set(back, joined)
            &&& #[trigger] is_step(sets, "map"@, set_members(from, wide))
            &&& #[trigger] is_step(sent, "write"@, write_members(sets, table))
            &&& #[trigger] is_step(held, "map"@, set_members(sent, back))
            &&& is_step(
                j,
                "map"@,
                map_members(held, Seq::empty(), "drop"@, gone_beside(set, joined)),
            )
        };
    lemma_map_read(j, held, Seq::empty(), false, gone_beside(set, joined), p);
    let b = *p->Map_input;
    lemma_set_read(held, sent, back, b);
    let c = *b->Map_input;
    lemma_write_read(sent, sets, table, c);
    let d = *c->Write_input;
    lemma_set_read(sets, from, wide, d);
    assert(beside_set(wide, set, joined) && back_set(back, joined));
}

/// What matters of such a write: each joined column is on the row behind it what it was
/// before, where no joined column has the name that another is put aside under.
pub(super) proof fn lemma_joined_as_before(
    row: Record,
    wide: Seq<(Text, means::Term)>,
    values: Seq<Value>,
    back: Seq<(Text, means::Term)>,
    gone: Seq<Text>,
    set: Seq<(String, Term)>,
    joined: Seq<Text>,
    i: int,
)
    requires
        0 <= i < joined.len(),
        forall|a: int, b: int|
            0 <= a < joined.len() && 0 <= b < joined.len() ==> #[trigger] joined[a] != put_aside(
                #[trigger] joined[b],
            ),
        wide.len() == set.len() + joined.len(),
        values.len() == wide.len(),
        forall|k: int|
            0 <= k < joined.len() ==> (#[trigger] wide[set.len() + k]).0 == put_aside(joined[k])
                && values[set.len() + k] == value_at(row, joined[k]),
        back.len() == joined.len(),
        forall|k: int| 0 <= k < joined.len() ==> (#[trigger] back[k]).0 == joined[k],
        gone == gone_beside(set, joined),
    ensures
        ({
            let sent = set_on(row, wide, None, nothing(), values);
            let read = Seq::new(back.len(), |k: int| value_at(sent, put_aside(joined[k])));
            let held = set_on(sent, back, None, nothing(), read);
            let out = staying(held, None, just(gone));
            &&& holds(out, joined[i])
            &&& value_at(out, joined[i]) == value_at(row, joined[i])
        }),
{
    let sent = set_on(row, wide, None, nothing(), values);
    let read = Seq::new(back.len(), |k: int| value_at(sent, put_aside(joined[k])));
    let held = set_on(sent, back, None, nothing(), read);
    let name = joined[i];
    // Where it is put aside last.
    lemma_last_of(joined, name, i);
    let last = choose|l: int|
        0 <= l < joined.len() && joined[l] == name && forall|m: int|
            l < m < joined.len() ==> #[trigger] joined[m] != name;
    let first = Seq::new(wide.len(), |k: int| (wide[k].0, values[k]));
    let at = set.len() + last;
    assert(wide[at].0 == put_aside(name));
    assert forall|m: int| at < m < first.len() implies (#[trigger] first[m]).0 != put_aside(
        name,
    ) by {
        let n = m - set.len();
        assert(wide[set.len() + n].0 == put_aside(joined[n]));
        if put_aside(joined[n]) == put_aside(name) {
            assert(put_aside(joined[n]).skip("$joined."@.len() as int) =~= joined[n]);
            assert(put_aside(name).skip("$joined."@.len() as int) =~= name);
        }
    }
    lemma_last_value(first, at);
    let left = staying(row, None, nothing());
    lemma_over(left, first, put_aside(name));
    assert(value_at(sent, put_aside(name)) == value_at(row, name));
    // Where it is read back last.
    let second = Seq::new(back.len(), |k: int| (back[k].0, read[k]));
    assert(back[last].0 == name);
    assert forall|m: int| last < m < second.len() implies (#[trigger] second[m]).0 != name by {
        assert(back[m].0 == joined[m]);
    }
    lemma_last_value(second, last);
    lemma_over(staying(sent, None, nothing()), second, name);
    assert(holds(held, name) && value_at(held, name) == value_at(row, name));
    // It is not left out.
    assert(!gone.contains(name)) by {
        if gone.contains(name) {
            let g = gone.index_of(name);
            let stay = names_of(set).filter(|n: Text| !joined.contains(n));
            if g < stay.len() {
                assert(stay.contains(name));
                names_of(set).lemma_filter_contains_rev(|n: Text| !joined.contains(n), name);
                assert(joined.contains(name));
            } else {
                let m = g - stay.len();
                assert(gone[g] == put_aside(joined[m]));
                assert(joined[i] != put_aside(joined[m]));
            }
        }
    }
    lemma_stays(held, None, just(gone), name);
}

/// A name of a list is there a last time.
proof fn lemma_last_of(all: Seq<Text>, name: Text, i: int)
    requires
        0 <= i < all.len(),
        all[i] == name,
    ensures
        exists|l: int|
            0 <= l < all.len() && all[l] == name && forall|m: int|
                l < m < all.len() ==> #[trigger] all[m] != name,
    decreases all.len() - i,
{
    if exists|m: int| i < m < all.len() && #[trigger] all[m] == name {
        let m = choose|m: int| i < m < all.len() && #[trigger] all[m] == name;
        lemma_last_of(all, name, m);
    }
}

/// The value of a name is the one it is listed with last.
proof fn lemma_last_value(of: Record, k: int)
    requires
        0 <= k < of.len(),
        forall|m: int| k < m < of.len() ==> (#[trigger] of[m]).0 != of[k].0,
    ensures
        holds(of, of[k].0),
        value_at(of, of[k].0) == of[k].1,
    decreases of.len(),
{
    let name = of[k].0;
    if k < of.len() - 1 {
        let rest = of.drop_last();
        assert(rest[k] == of[k]);
        assert forall|m: int| k < m < rest.len() implies (#[trigger] rest[m]).0 != rest[k].0 by {
            assert(rest[m] == of[m]);
        }
        assert(of[of.len() - 1].0 != name);
        lemma_last_value(rest, k);
        assert(place(of, name) == place(rest, name));
        lemma_listed(rest, name);
        lemma_place_within(rest, name);
        assert(of[place(rest, name)] == rest[place(rest, name)]);
    } else {
        assert(of.last() == of[k]);
    }
}

/// The place of a name is in the row.
proof fn lemma_place_within(of: Record, name: Text)
    ensures
        -1 <= place(of, name) < of.len(),
    decreases of.len(),
{
    if of.len() > 0 {
        lemma_place_within(of.drop_last(), name);
    }
}

} // verus!
