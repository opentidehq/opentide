//! `groupBy()` by named fields with functions: what the node with keys and several aggregates
//! gives.
//!
//! It is one `group` node, as `groups` has it for `count()` alone, with an aggregate for each
//! function. Each row of its output is the row of one group of the texts of the fields
//! ([`of_group`]): the values of its key, and what each aggregate says of the rows of the group
//! that it read, which past the limit of groups may be some of them
//! (`members::says_in` says what that is).
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_mir::json as _;
#[cfg(verus_keep_ghost)]
use opentide_semantics::canonical::get;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{
    Crumb, Env, Scope, Stop, Table, Tuple, behind as rows_behind, each_row, is_order, picked,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::equation::group_is;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::keys::{Group, Groups, grouped_by, keys_of, those};
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{World, table};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::nodes;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value, over};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::{ListKey, MissingKey, PastGroups};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::super::super::meaning::column_of;
#[cfg(verus_keep_ghost)]
use super::super::folds::Said;
#[cfg(verus_keep_ghost)]
use super::super::{May, Shape, arranged, events, fit, flows, sits, worth_there};
#[cfg(verus_keep_ghost)]
use super::groups::{
    group_taken, kept_groups, key_values, lemma_node_taken, lemma_one_way, lemma_reads_keys,
    lemma_same_keys, lemma_same_rows_given, lemma_some_rows, read_rows, text_keys, text_said,
};
#[cfg(verus_keep_ghost)]
use super::members::{said_in, says_in};
#[cfg(verus_keep_ghost)]
use crate::form::Term;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
#[cfg(verus_keep_ghost)]
use crate::made::nodes::{is_node, lemma_count, lemma_group_says, lemma_set, says_aggregate};
#[cfg(verus_keep_ghost)]
use crate::made::{each_pair, says_plan, says_term};
#[cfg(verus_keep_ghost)]
use crate::told::folded::members::lemma_keyed_groups;
#[cfg(verus_keep_ghost)]
use crate::told::groups::{is_grouped, keys_by};
#[cfg(verus_keep_ghost)]
use crate::told::lemma_each;
#[cfg(verus_keep_ghost)]
use crate::told::plans::{Ground, Names, ground, has_plans, lemma_node, lemma_table_of};

verus! {

/// Whether a plan of a draft is a `group` by these keys with these aggregates, and a limit of
/// groups past which a group may lack rows.
pub open spec fn general_node(
    j: formal::Json,
    input: formal::Json,
    keys: formal::Json,
    aggs: Seq<formal::Json>,
    limit: formal::Json,
) -> bool {
    is_node(
        j,
        "group"@,
        seq![
            ("input"@, input),
            ("keys"@, keys),
            ("missing_key"@, MissingKey::Same.formal()),
            ("aggs"@, formal::Json::List(aggs)),
            ("max_groups"@, limit),
            ("past"@, PastGroups::Partial.formal()),
        ],
    )
}

/// The values of the key of a group under the columns of the fields.
pub open spec fn key_part(fields: Seq<Text>, values: Seq<Value>) -> Record {
    over(
        Seq::empty(),
        Seq::new(
            fields.len(),
            |c: int| (column_of(fields[c]), opentide_semantics::keys::with_ints(values[c])),
        ),
    )
}

/// What the aggregates gave under their columns.
pub open spec fn said_part(names: Seq<Text>, got: Seq<Value>) -> Seq<(Text, Value)> {
    Seq::new(names.len(), |k: int| (column_of(names[k]), got[k]))
}

/// The row of a group.
pub open spec fn general_row(
    fields: Seq<Text>,
    values: Seq<Value>,
    names: Seq<Text>,
    got: Seq<Value>,
) -> Record {
    over(key_part(fields, values), said_part(names, got))
}

/// Whether what an aggregate gave of some rows of a group says what it has to of their
/// events, in any order of them.
pub open spec fn got_says(
    g: Ground,
    s: Shape,
    rows: Table,
    members: Seq<int>,
    said: Said,
    v: Value,
) -> bool {
    forall|order: Seq<int>| #[trigger]
        is_order(order, members.len()) ==> said(
            g.env,
            arranged(events(g, s, those(rows, members)), order),
            v,
        )
}

/// Whether these are some of the rows of a group, one at least, each once.
pub open spec fn some_rows(members: Seq<int>, of: Seq<int>) -> bool {
    &&& members.len() > 0
    &&& members.no_duplicates()
    &&& forall|m: int| 0 <= m < members.len() ==> of.contains(#[trigger] members[m])
}

/// One row of the output: that of a group, of which it read some rows, and what each
/// aggregate gave of them.
pub open spec fn of_group(
    g: Ground,
    s: Shape,
    fields: Seq<Text>,
    names: Seq<Text>,
    said: Seq<Said>,
    rows: Table,
    group: Group,
    members: Seq<int>,
    got: Seq<Value>,
    row: Record,
) -> bool {
    &&& some_rows(members, group.rows)
    &&& got.len() == names.len()
    &&& row == general_row(fields, group.values, names, got)
    &&& forall|j: int|
        0 <= j < names.len() ==> got_says(g, s, rows, members, #[trigger] said[j], got[j])
}

/// What the node gives of the rows of its input.
pub open spec fn general_gave(
    g: Ground,
    s: Shape,
    fields: Seq<Text>,
    names: Seq<Text>,
    said: Seq<Said>,
    rows: Table,
    groups: Seq<Group>,
    most: nat,
    out: Table,
    pick: Seq<int>,
    members: Seq<Seq<int>>,
    got: Seq<Seq<Value>>,
) -> bool {
    &&& is_grouped(rows, text_keys(g, s, fields), groups)
    &&& forall|i: int| 0 <= i < groups.len() ==> (#[trigger] groups[i]).values.len() == fields.len()
    &&& pick.len() == out.len() && members.len() == out.len() && got.len() == out.len()
    &&& pick.no_duplicates()
    &&& out.len() == if most < groups.len() {
        most
    } else {
        groups.len()
    }
    &&& most >= groups.len() ==> forall|k: int|
        0 <= k < out.len() ==> #[trigger] pick[k] == k && members[k] == groups[k].rows
    &&& forall|k: int|
        0 <= k < out.len() ==> 0 <= #[trigger] pick[k] < groups.len() && of_group(
            g,
            s,
            fields,
            names,
            said,
            rows,
            groups[pick[k]],
            members[k],
            got[k],
            out[k].row,
        )
}

/// What the node is read as.
proof fn lemma_read_general(
    j: formal::Json,
    input: formal::Json,
    pairs: Seq<(String, Term)>,
    aggs: Seq<formal::Json>,
    limit: formal::Json,
    p: means::Plan,
)
    requires
        general_node(j, input, each_pair(pairs), aggs, limit),
        says_plan(j, p),
    ensures
        p matches means::Plan::Group {
            input: under,
            names,
            keys,
            aggs: of,
            max_groups,
            past,
            on_empty,
        } && says_plan(input, *under) && names.len() == pairs.len() && keys.terms.len()
            == pairs.len() && (forall|k: int|
            0 <= k < pairs.len() ==> #[trigger] names[k] == pairs[k].0@ && says_term(
                pairs[k].1.formal(),
                keys.terms[k],
            )) && keys.missing == Some(means::Choice::Set(MissingKey::Same)) && keys.list
            == means::Choice::Set(ListKey::Whole) && of.len() == aggs.len() && (forall|k: int|
            0 <= k < aggs.len() ==> says_aggregate(aggs[k], #[trigger] of[k])) && (forall|
            c: means::Choice<nat>,
        | #[trigger]
            opentide_semantics::form::count(limit) == Some(c) ==> max_groups == Some(c)) && (
        max_groups is Some ==> opentide_semantics::form::count(limit) == max_groups)
            && max_groups is Some && past == Some(means::Choice::Set(PastGroups::Partial))
            && on_empty is None,
{
    reveal_strlit("node");
    reveal_strlit("input");
    reveal_strlit("keys");
    reveal_strlit("missing_key");
    reveal_strlit("list_key");
    reveal_strlit("aggs");
    reveal_strlit("max_groups");
    reveal_strlit("past");
    reveal_strlit("on_empty");
    let members = seq![
        ("input"@, input),
        ("keys"@, each_pair(pairs)),
        ("missing_key"@, MissingKey::Same.formal()),
        ("aggs"@, formal::Json::List(aggs)),
        ("max_groups"@, limit),
        ("past"@, PastGroups::Partial.formal()),
    ];
    lemma_node(j, "group"@, members);
    assert(members[0].0 == "input"@ && members[1].0 == "keys"@ && members[2].0 == "missing_key"@
        && members[3].0 == "aggs"@ && members[4].0 == "max_groups"@ && members[5].0 == "past"@);
    assert(get(j, "input"@) == Some(input));
    assert(get(j, "keys"@) == Some(each_pair(pairs)));
    assert(get(j, "missing_key"@) == Some(MissingKey::Same.formal()));
    assert(get(j, "aggs"@) == Some(formal::Json::List(aggs)));
    assert(get(j, "max_groups"@) == Some(limit));
    assert(get(j, "past"@) == Some(PastGroups::Partial.formal()));
    assert(get(j, "list_key"@) is None);
    assert(get(j, "on_empty"@) is None);
    lemma_group_says(j, p);
    if let means::Plan::Group { names, keys, aggs: of, past, .. } = p {
        let zipped = names.zip_with(keys.terms);
        let written = each_pair(pairs)->List_0;
        assert(written.len() == pairs.len());
        assert(zipped.len() == pairs.len());
        assert forall|k: int| 0 <= k < pairs.len() implies #[trigger] names[k] == pairs[k].0@
            && says_term(pairs[k].1.formal(), keys.terms[k]) by {
            assert(written[k] == crate::made::pair(pairs[k]));
            assert(zipped[k] == (names[k], keys.terms[k]));
        }
        assert forall|k: int| 0 <= k < aggs.len() implies says_aggregate(
            aggs[k],
            #[trigger] of[k],
        ) by {}
        if let Some(c) = keys.missing {
            lemma_set(MissingKey::Same, c);
        }
        if let Some(c) = past {
            lemma_set(PastGroups::Partial, c);
        }
    }
}

/// Some of the rows of a group, as the engine picks them.
proof fn lemma_picked_some(e: Env, site: opentide_semantics::env::Site, rows: Seq<int>)
    requires
        rows.len() > 0,
        rows.no_duplicates(),
    ensures
        some_rows(nodes::some_of(e, site, rows), rows),
{
    lemma_some_rows(e, site, rows);
    let order = picked(e, site, rows.len() + 1);
    assert(is_order(order, (rows.len() + 1) as nat));
    let end = order.index_of(rows.len() as int);
    let got = nodes::some_of(e, site, rows);
    if 0 < end <= rows.len() {
        assert(order.contains(rows.len() as int)) by {
            if !order.contains(rows.len() as int) {
                crate::cql::flow::folds::lemma_order_hits(order, (rows.len() + 1) as nat);
            }
        }
        assert(order[end] == rows.len() as int);
        let stay = order.take(end);
        assert forall|i: int| 0 <= i < stay.len() implies 0 <= #[trigger] stay[i] < rows.len() by {
            assert(stay[i] == order[i]);
            assert(order[i] != order[end]);
        }
        assert forall|a: int, b: int|
            0 <= a < got.len() && 0 <= b < got.len() && a != b implies got[a] != got[b] by {
            assert(stay[a] == order[a] && stay[b] == order[b]);
            assert(order[a] != order[b]);
        }
        assert forall|m: int| 0 <= m < got.len() implies rows.contains(#[trigger] got[m]) by {
            assert(got[m] == rows[stay[m]]);
        }
    } else {
        assert forall|m: int| 0 <= m < got.len() implies rows.contains(#[trigger] got[m]) by {}
    }
}

/// The groups of the rows by the texts of the fields.
#[verifier::spinoff_prover]
proof fn lemma_text_groups(
    w: World,
    keys: means::Keyed,
    at: Scope,
    names: Names,
    s: Shape,
    fields: Seq<Text>,
    pairs: Seq<(String, Term)>,
    keyed: Seq<Text>,
    rows: Table,
)
    requires
        has_plans(w, names),
        pairs.len() == fields.len(),
        forall|f: int|
            0 <= f < fields.len() ==> (#[trigger] pairs[f]).0@ == column_of(fields[f])
                && worth_there(names, s.query, s.cols, pairs[f].1, text_said(fields[f])),
        keyed.len() == pairs.len(),
        keys.terms.len() == pairs.len(),
        forall|k: int|
            0 <= k < pairs.len() ==> #[trigger] keyed[k] == pairs[k].0@ && says_term(
                pairs[k].1.formal(),
                keys.terms[k],
            ),
        keys.missing == Some(means::Choice::Set(MissingKey::Same)),
        keys.list == means::Choice::Set(ListKey::Whole),
        forall|i: int| 0 <= i < rows.len() ==> fit(ground(w), s, (#[trigger] rows[i]).row),
    ensures
        grouped_by(opentide_semantics::meaning::keyed(w, keys), rows, at, rows.len()) matches Ok(
            found,
        ) && found.alone == Seq::<int>::empty() && is_grouped(
            rows,
            text_keys(ground(w), s, fields),
            found.groups,
        ) && forall|g: int|
            0 <= g < found.groups.len() ==> (#[trigger] found.groups[g]).values.len()
                == fields.len(),
{
    hide(fit);
    hide(worth_there);
    hide(key_values);
    let g = ground(w);
    let values = |row: Record| key_values(g, s, fields, row);
    let good = |row: Record| fit(g, s, row);
    assert forall|k: int| 0 <= k < pairs.len() implies #[trigger] keyed[k] == pairs[k].0@ by {
        assert(keyed[k] == pairs[k].0@);
    }
    assert forall|k: int| 0 <= k < pairs.len() implies says_term(
        (#[trigger] pairs[k]).1.formal(),
        keys.terms[k],
    ) by {
        assert(keyed[k] == pairs[k].0@);
    }
    lemma_reads_keys(w, at, names, s, fields, pairs, keyed, keys.terms, rows);
    assert forall|row: Record| (#[trigger] values(row)).len() == keys.terms.len() by {
        reveal(key_values);
    }
    lemma_keyed_groups(w, keys, at, rows, values, good);
    let found = grouped_by(opentide_semantics::meaning::keyed(w, keys), rows, at, rows.len())->Ok_0;
    // The keys of a row are one: the texts of its fields.
    assert forall|i: int| 0 <= i < rows.len() implies #[trigger] keys_by(w.env, keys, values)(
        rows[i].row,
    ) == seq![values(rows[i].row)] by {
        reveal(key_values);
        let mine = values(rows[i].row);
        assert forall|f: int| 0 <= f < mine.len() implies opentide_semantics::value::one(
            #[trigger] mine[f],
        ) == mine[f] by {}
        lemma_one_way(mine);
        assert(crate::told::groups::keys_in(MissingKey::Same, ListKey::Whole, mine) == seq![mine]);
    }
    let ours = |r: Record| seq![values(r)];
    assert(is_grouped(rows, ours, found.groups)) by {
        lemma_same_keys(rows, keys_by(w.env, keys, values), ours, found.groups);
    }
    lemma_same_keys(rows, ours, text_keys(g, s, fields), found.groups);
}

/// What the aggregates of the node give of the rows of one group.
proof fn lemma_one_got(
    w: World,
    names_p: Names,
    s: Shape,
    aggs: Seq<formal::Json>,
    of: Seq<means::Aggregate>,
    names: Seq<Text>,
    said: Seq<Said>,
    rows: Table,
    members: Seq<int>,
    turn: opentide_semantics::env::Site,
    at: Scope,
)
    requires
        has_plans(w, names_p),
        aggs.len() == names.len(),
        said.len() == names.len(),
        of.len() == aggs.len(),
        forall|k: int| 0 <= k < aggs.len() ==> says_aggregate(aggs[k], #[trigger] of[k]),
        forall|k: int|
            0 <= k < aggs.len() ==> says_in(
                names_p,
                s,
                #[trigger] aggs[k],
                column_of(names[k]),
                said[k],
            ),
        forall|i: int| 0 <= i < rows.len() ==> fit(ground(w), s, (#[trigger] rows[i]).row),
        forall|k: int| 0 <= k < members.len() ==> 0 <= #[trigger] members[k] < rows.len(),
    ensures
        ({
            let made = opentide_semantics::meaning::aggs(w, of);
            exists|got: Seq<Value>|
                #![trigger got.len()]
                got.len() == names.len() && nodes::aggregates(w.env, made, rows, members, turn, at)
                    == Ok::<Record, Stop>(said_part(names, got)) && forall|j: int|
                    0 <= j < names.len() ==> got_says(
                        ground(w),
                        s,
                        rows,
                        members,
                        #[trigger] said[j],
                        got[j],
                    )
        }),
{
    let g = ground(w);
    let made = opentide_semantics::meaning::aggs(w, of);
    assert(made.len() == of.len() && forall|k: int|
        0 <= k < of.len() ==> #[trigger] made[k] == opentide_semantics::meaning::agg(w, of[k])) by {
        reveal(opentide_semantics::meaning::aggs);
        reveal(opentide_semantics::meaning::agg);
    }
    let f = |i: int|
        opentide_semantics::aggregate::aggregate(w.env, made[i], rows, members, turn, at);
    let got = Seq::new(of.len(), |i: int| f(i)->Ok_0);
    let first = Seq::new(members.len(), |i: int| i);
    assert(is_order(first, members.len()));
    assert forall|j: int| 0 <= j < names.len() implies #[trigger] f(j) == Ok::<Value, Stop>(got[j])
        && made[j].agg.name == column_of(names[j]) && got_says(
        g,
        s,
        rows,
        members,
        said[j],
        got[j],
    ) by {
        assert(says_in(names_p, s, aggs[j], column_of(names[j]), said[j]));
        assert(says_aggregate(aggs[j], of[j]));
        assert(made[j] == opentide_semantics::meaning::agg(w, of[j]));
        assert(made[j].agg == of[j]) by {
            reveal(opentide_semantics::meaning::agg);
        }
        assert(said_in(
            names_p,
            s,
            aggs[j],
            column_of(names[j]),
            said[j],
            w,
            of[j],
            rows,
            members,
            turn,
            at,
            first,
        ));
        assert forall|order: Seq<int>| #[trigger] is_order(order, members.len()) implies said[j](
            g.env,
            arranged(events(g, s, those(rows, members)), order),
            got[j],
        ) by {
            assert(said_in(
                names_p,
                s,
                aggs[j],
                column_of(names[j]),
                said[j],
                w,
                of[j],
                rows,
                members,
                turn,
                at,
                order,
            ));
        }
    }
    assert forall|k: int| 0 <= k < made.len() implies #[trigger] f(k) is Ok by {
        assert(f(k) == Ok::<Value, Stop>(got[k]));
    }
    lemma_each(made.len(), f);
    let values = opentide_semantics::env::each(made.len(), f)->Ok_0;
    assert(values =~= got) by {
        assert forall|k: int| 0 <= k < made.len() implies #[trigger] values[k] == got[k] by {
            assert(f(k) == Ok::<Value, Stop>(values[k]));
        }
    }
    assert(Seq::new(made.len(), |i: int| (made[i].agg.name, values[i])) =~= said_part(names, got))
        by {
        assert forall|i: int| 0 <= i < made.len() implies (#[trigger] made[i]).agg.name
            == column_of(names[i]) by {
            assert(f(i) == Ok::<Value, Stop>(got[i]));
        }
    }
    assert(got.len() == names.len());
}

/// What the node makes of the groups that it keeps.
#[verifier::spinoff_prover]
proof fn lemma_general_rows(
    w: World,
    names_p: Names,
    s: Shape,
    aggs: Seq<formal::Json>,
    of: Seq<means::Aggregate>,
    fields: Seq<Text>,
    keyed: Seq<Text>,
    by: opentide_semantics::keys::KeyedBy,
    names: Seq<Text>,
    said: Seq<Said>,
    rows: Table,
    found: Groups,
    most: nat,
    at: Scope,
)
    requires
        has_plans(w, names_p),
        fields.len() > 0,
        keyed == Seq::new(fields.len(), |f: int| column_of(fields[f])),
        most >= 1,
        aggs.len() == names.len(),
        said.len() == names.len(),
        of.len() == aggs.len(),
        forall|k: int| 0 <= k < aggs.len() ==> says_aggregate(aggs[k], #[trigger] of[k]),
        forall|k: int|
            0 <= k < aggs.len() ==> says_in(
                names_p,
                s,
                #[trigger] aggs[k],
                column_of(names[k]),
                said[k],
            ),
        forall|i: int| 0 <= i < rows.len() ==> fit(ground(w), s, (#[trigger] rows[i]).row),
        grouped_by(by, rows, at.part(0), rows.len()) == Ok::<Groups, Stop>(found),
        found.alone == Seq::<int>::empty(),
        is_grouped(rows, text_keys(ground(w), s, fields), found.groups),
        forall|g: int|
            0 <= g < found.groups.len() ==> (#[trigger] found.groups[g]).values.len()
                == fields.len(),
    ensures
        nodes::group(
            w.env,
            rows,
            keyed,
            by,
            opentide_semantics::meaning::aggs(w, of),
            Some(most),
            Some(PastGroups::Partial),
            None,
            at,
        ) is Ok,
        exists|pick: Seq<int>, members: Seq<Seq<int>>, got: Seq<Seq<Value>>| #[trigger]
            general_gave(
                ground(w),
                s,
                fields,
                names,
                said,
                rows,
                found.groups,
                most,
                nodes::group(
                    w.env,
                    rows,
                    keyed,
                    by,
                    opentide_semantics::meaning::aggs(w, of),
                    Some(most),
                    Some(PastGroups::Partial),
                    None,
                    at,
                )->Ok_0,
                pick,
                members,
                got,
            ),
{
    hide(grouped_by);
    hide(nodes::aggregates);
    hide(fit);
    hide(got_says);
    hide(text_keys);
    let g0 = ground(w);
    let e = w.env;
    let made = opentide_semantics::meaning::aggs(w, of);
    let all = found.groups;
    let site = at.site.at(Crumb::Part(1));
    let pick = if most < all.len() {
        picked(e, site, all.len()).take(most as int)
    } else {
        Seq::new(all.len(), |k: int| k)
    };
    let kept = kept_groups(e, all, Some(most), at);
    assert(pick.len() == kept.len() && pick.no_duplicates() && forall|k: int|
        0 <= k < kept.len() ==> 0 <= #[trigger] pick[k] < all.len() && kept[k] == all[pick[k]]) by {
        if most < all.len() {
            let order = picked(e, site, all.len());
            assert(is_order(order, all.len()));
            assert forall|k: int| 0 <= k < kept.len() implies 0 <= #[trigger] pick[k] < all.len()
                && kept[k] == all[pick[k]] by {
                assert(pick[k] == order[k]);
            }
            assert forall|a: int, b: int|
                0 <= a < pick.len() && 0 <= b < pick.len() && a != b implies pick[a] != pick[b] by {
                assert(pick[a] == order[a] && pick[b] == order[b]);
            }
        }
    }
    let members = Seq::new(
        kept.len(),
        |k: int| read_rows(e, all, Some(most), Some(PastGroups::Partial), at, k),
    );
    assert forall|k: int| 0 <= k < kept.len() implies some_rows(#[trigger] members[k], kept[k].rows)
        && forall|m: int|
        0 <= m < members[k].len() ==> 0 <= #[trigger] members[k][m] < rows.len() by {
        let group = all[pick[k]];
        assert(kept[k] == group);
        assert(group.rows.len() > 0 && crate::told::groups::rises(group.rows));
        assert(group.rows.no_duplicates()) by {
            assert forall|a: int, b: int|
                0 <= a < group.rows.len() && 0 <= b < group.rows.len() && a
                    != b implies group.rows[a] != group.rows[b] by {
                if a < b {
                    assert(group.rows[a] < group.rows[b]);
                } else {
                    assert(group.rows[b] < group.rows[a]);
                }
            }
        }
        if most < all.len() {
            lemma_picked_some(e, at.part(2).part(k as nat).site, group.rows);
        }
        assert forall|m: int| 0 <= m < members[k].len() implies 0 <= #[trigger] members[k][m]
            < rows.len() by {
            assert(group.rows.contains(members[k][m]));
            assert(all[pick[k]].rows.contains(members[k][m]));
        }
    }
    let turn = at.part(3).site;
    let gave = |k: int, got: Seq<Value>|
        got.len() == names.len() && nodes::aggregates(
            e,
            made,
            rows,
            members[k],
            turn,
            at.part(3).part(k as nat),
        ) == Ok::<Record, Stop>(said_part(names, got)) && forall|j: int|
            0 <= j < names.len() ==> got_says(g0, s, rows, members[k], #[trigger] said[j], got[j]);
    let got = Seq::new(kept.len(), |k: int| choose|got: Seq<Value>| #[trigger] gave(k, got));
    assert forall|k: int| 0 <= k < kept.len() implies gave(k, #[trigger] got[k]) by {
        assert(some_rows(members[k], kept[k].rows));
        lemma_one_got(
            w,
            names_p,
            s,
            aggs,
            of,
            names,
            said,
            rows,
            members[k],
            turn,
            at.part(3).part(k as nat),
        );
        let found_got = choose|one: Seq<Value>|
            #![trigger one.len()]
            one.len() == names.len() && nodes::aggregates(
                e,
                made,
                rows,
                members[k],
                turn,
                at.part(3).part(k as nat),
            ) == Ok::<Record, Stop>(said_part(names, one)) && forall|j: int|
                0 <= j < names.len() ==> got_says(
                    g0,
                    s,
                    rows,
                    members[k],
                    #[trigger] said[j],
                    one[j],
                );
        assert(gave(k, found_got));
    }
    let out = Seq::new(
        kept.len(),
        |k: int|
            Tuple {
                row: general_row(fields, kept[k].values, names, got[k]),
                behind: rows_behind(those(rows, members[k])),
            },
    );
    lemma_general_step(e, rows, fields, keyed, by, made, names, most, at, found, members, got, out);
    assert(general_gave(g0, s, fields, names, said, rows, all, most, out, pick, members, got)) by {
        assert forall|k: int| 0 <= k < out.len() implies 0 <= #[trigger] pick[k] < all.len()
            && of_group(
            g0,
            s,
            fields,
            names,
            said,
            rows,
            all[pick[k]],
            members[k],
            got[k],
            out[k].row,
        ) by {
            assert(gave(k, got[k]));
            assert(some_rows(members[k], kept[k].rows));
        }
        if most >= all.len() {
            assert forall|k: int| 0 <= k < out.len() implies #[trigger] pick[k] == k && members[k]
                == all[k].rows by {}
        }
    }
    assert(nodes::group(e, rows, keyed, by, made, Some(most), Some(PastGroups::Partial), None, at)
        == Ok::<Table, Stop>(out));
    assert(general_gave(
        ground(w),
        s,
        fields,
        names,
        said,
        rows,
        found.groups,
        most,
        nodes::group(
            w.env,
            rows,
            keyed,
            by,
            opentide_semantics::meaning::aggs(w, of),
            Some(most),
            Some(PastGroups::Partial),
            None,
            at,
        )->Ok_0,
        pick,
        members,
        got,
    ));
}

/// The node, where each group that it keeps has these values of its aggregates.
#[verifier::spinoff_prover]
proof fn lemma_general_step(
    e: Env,
    rows: Table,
    fields: Seq<Text>,
    keyed: Seq<Text>,
    by: opentide_semantics::keys::KeyedBy,
    made: Seq<opentide_semantics::aggregate::AggregateOf>,
    names: Seq<Text>,
    most: nat,
    at: Scope,
    found: Groups,
    members: Seq<Seq<int>>,
    got: Seq<Seq<Value>>,
    out: Table,
)
    requires
        fields.len() > 0,
        keyed == Seq::new(fields.len(), |f: int| column_of(fields[f])),
        grouped_by(by, rows, at.part(0), rows.len()) == Ok::<Groups, Stop>(found),
        found.alone == Seq::<int>::empty(),
        forall|g: int|
            0 <= g < found.groups.len() ==> (#[trigger] found.groups[g]).values.len()
                == fields.len(),
        ({
            let kept = kept_groups(e, found.groups, Some(most), at);
            &&& out.len() == kept.len()
            &&& members.len() == kept.len()
            &&& got.len() == kept.len()
            &&& forall|k: int|
                0 <= k < kept.len() ==> (#[trigger] kept[k]).values.len() == fields.len()
                    && members[k] == read_rows(
                    e,
                    found.groups,
                    Some(most),
                    Some(PastGroups::Partial),
                    at,
                    k,
                )
            &&& forall|k: int|
                0 <= k < kept.len() ==> nodes::aggregates(
                    e,
                    made,
                    rows,
                    members[k],
                    at.part(3).site,
                    at.part(3).part(k as nat),
                ) == Ok::<Record, Stop>(said_part(names, #[trigger] got[k]))
            &&& forall|k: int|
                0 <= k < kept.len() ==> #[trigger] out[k] == (Tuple {
                    row: general_row(fields, kept[k].values, names, got[k]),
                    behind: rows_behind(those(rows, members[k])),
                })
        }),
    ensures
        nodes::group(e, rows, keyed, by, made, Some(most), Some(PastGroups::Partial), None, at)
            == Ok::<Table, Stop>(out),
{
    hide(grouped_by);
    hide(nodes::aggregates);
    let kept = kept_groups(e, found.groups, Some(most), at);
    let may_lack = most < found.groups.len();
    lemma_node_taken(
        e,
        rows,
        keyed,
        by,
        made,
        Some(most),
        Some(PastGroups::Partial),
        None,
        at,
        found,
    );
    let step = group_taken(e, rows, keyed, by, made, at, kept, may_lack);
    assert forall|k: int| 0 <= k < kept.len() implies #[trigger] step(k) == Ok::<Table, Stop>(
        seq![out[k]],
    ) by {
        let group = kept[k];
        assert(group.values.len() == keyed.len());
        let key_columns = Seq::new(
            keyed.len(),
            |c: int| (keyed[c], opentide_semantics::keys::with_ints(group.values[c])),
        );
        assert(key_columns =~= Seq::new(
            fields.len(),
            |c: int| (column_of(fields[c]), opentide_semantics::keys::with_ints(group.values[c])),
        ));
        assert(out[k].row == general_row(fields, group.values, names, got[k]));
        assert(step(k)->Ok_0 =~= seq![out[k]]);
    }
    lemma_same_rows_given(kept.len(), step, out);
}

/// What the node gives of the rows of a flow.
#[verifier::spinoff_prover]
pub proof fn lemma_general_node(
    w: World,
    p: means::Plan,
    at: Scope,
    j: formal::Json,
    input: formal::Json,
    names_p: Names,
    s: Shape,
    may: May,
    fields: Seq<Text>,
    pairs: Seq<(String, Term)>,
    aggs: Seq<formal::Json>,
    names: Seq<Text>,
    said: Seq<Said>,
    limit: formal::Json,
    most: u32,
)
    requires
        has_plans(w, names_p),
        says_plan(j, p),
        general_node(j, input, each_pair(pairs), aggs, limit),
        flows(input, names_p, s, may),
        fields.len() > 0,
        most >= 1,
        pairs.len() == fields.len(),
        forall|f: int|
            0 <= f < fields.len() ==> (#[trigger] pairs[f]).0@ == column_of(fields[f])
                && worth_there(names_p, s.query, s.cols, pairs[f].1, text_said(fields[f])),
        aggs.len() == names.len(),
        said.len() == names.len(),
        forall|k: int|
            0 <= k < aggs.len() ==> says_in(
                names_p,
                s,
                #[trigger] aggs[k],
                column_of(names[k]),
                said[k],
            ),
        limit == most.formal() || exists|who: crate::form::From| #[trigger]
            crate::made::nodes::by_whom(most.formal(), who) == limit,
    ensures
        p is Group,
        table(w, *p->Group_input, at.part(0)) matches Ok(rows) && sits(ground(w), s, may, rows),
        table(w, p, at) matches Ok(out) && exists|
            groups: Seq<Group>,
            pick: Seq<int>,
            members: Seq<Seq<int>>,
            got: Seq<Seq<Value>>,
        | #[trigger]
            general_gave(
                ground(w),
                s,
                fields,
                names,
                said,
                table(w, *p->Group_input, at.part(0))->Ok_0,
                groups,
                most as nat,
                out,
                pick,
                members,
                got,
            ),
{
    let first = |g: Ground, rows: Table| sits(g, s, may, rows);
    let g = ground(w);
    lemma_read_general(j, input, pairs, aggs, limit, p);
    if let means::Plan::Group {
        input: under,
        names: keyed,
        keys,
        aggs: of,
        max_groups,
        past,
        on_empty,
    } = p {
        lemma_table_of(w, input, *under, at.part(0), names_p, first);
        let rows = table(w, *under, at.part(0))->Ok_0;
        assert(sits(g, s, may, rows));
        assert forall|i: int| 0 <= i < rows.len() implies fit(g, s, (#[trigger] rows[i]).row) by {}
        lemma_count(most, max_groups->Some_0);
        if limit != most.formal() {
            let who = choose|who: crate::form::From| #[trigger]
                crate::made::nodes::by_whom(most.formal(), who) == limit;
            assert(crate::made::nodes::by_whom(most.formal(), who) == limit);
        }
        assert(opentide_semantics::form::count(limit) == max_groups);
        assert(max_groups == Some(means::Choice::Set(most as nat)));
        assert(opentide_semantics::env::taken_if(w.env, max_groups) == Some(most as nat));
        assert(opentide_semantics::env::taken_if(w.env, past) == Some(PastGroups::Partial));
        assert(keyed =~= Seq::new(fields.len(), |f: int| column_of(fields[f]))) by {
            assert forall|f: int| 0 <= f < fields.len() implies #[trigger] keyed[f] == column_of(
                fields[f],
            ) by {
                assert(pairs[f].0@ == column_of(fields[f]));
            }
        }
        group_is(w, p, at);
        let by = opentide_semantics::meaning::keyed(w, keys);
        let node_at = at.part(9);
        lemma_text_groups(w, keys, node_at.part(0), names_p, s, fields, pairs, keyed, rows);
        let found = grouped_by(by, rows, node_at.part(0), rows.len())->Ok_0;
        lemma_general_rows(
            w,
            names_p,
            s,
            aggs,
            of,
            fields,
            keyed,
            by,
            names,
            said,
            rows,
            found,
            most as nat,
            node_at,
        );
        let out = table(w, p, at)->Ok_0;
        let (pick, members, got) = choose|
            pick: Seq<int>,
            members: Seq<Seq<int>>,
            got: Seq<Seq<Value>>,
        | #[trigger]
            general_gave(
                g,
                s,
                fields,
                names,
                said,
                rows,
                found.groups,
                most as nat,
                out,
                pick,
                members,
                got,
            );
        assert(general_gave(
            g,
            s,
            fields,
            names,
            said,
            rows,
            found.groups,
            most as nat,
            out,
            pick,
            members,
            got,
        ));
    }
}

} // verus!
