//! A stage that changes each row by itself: the plan is a `map`, whose terms are read of the row
//! as it was.
//!
//! What is proved: what a `map` that the lowering writes is ([`maps`]), what stands under each
//! name of a row that it makes ([`lemma_made_row`]), and that a `map` whose terms are worth these
//! values makes these rows ([`lemma_maps_made`]), as `flows::lemma_mapped_flow` asks.
//!
//! Only ghost code: a normal build has none of it.
use opentide_semantics::canonical::get;

use opentide_semantics::env::Scope;
use opentide_semantics::form;
use opentide_semantics::json as formal;
use opentide_semantics::meaning::World;
use opentide_semantics::module as means;
use opentide_semantics::nodes::{names_it, staying};
use opentide_semantics::value::{Record, Text, Value, in_order, one, over};
use vstd::prelude::*;

use super::Lowering;
use super::cells::{cell, is_plain_row, lemma_left_row, lemma_written};
use super::columns::texts_of;
use super::flows::{cells_made, cols_of, is_among, is_mapped, is_row, names};
use super::held::is_flat;
use super::meaning::stages::Flow;
use super::table::Table;
use crate::form::{Term, Value as _};
use crate::made::nodes::{is_node, lemma_map_says, pairs_say};
use crate::made::{each, each_pair, pair, says_plan, says_term};
use crate::told::plans::{Ground, ground, has_plans, lemma_node};
use crate::told::rows::set_on;
use crate::told::{gives, worth};

verus! {

/// No column.
pub open spec fn no_names() -> means::Naming {
    means::Naming { names: Seq::empty(), like: Seq::empty() }
}

/// Whether a plan is read as a `map` of another, which sets these columns to these terms, and of
/// whose columns those stay that `keep` and `drop` say.
pub open spec fn maps(
    j: formal::Json,
    of: formal::Json,
    set: Seq<(Text, formal::Json)>,
    keep: Option<means::Naming>,
    drop: means::Naming,
) -> bool {
    forall|p: means::Plan| #[trigger]
        says_plan(j, p) ==> (p matches means::Plan::Map { input, set: made, keep: k, drop: d }
            && says_plan(of, *input) && k == keep && d == drop && made.len() == set.len() && forall|
            i: int,
        |
            0 <= i < made.len() ==> (#[trigger] made[i]).0 == set[i].0 && says_term(
                set[i].1,
                made[i].1,
            ))
}

/// The columns and terms that a `map` is written with.
pub open spec fn sets(of: Seq<(String, Term)>) -> Seq<(Text, formal::Json)> {
    of.map_values(|one: (String, Term)| (one.0@, one.1.formal()))
}

/// A `map` that sets columns, and lets all others stay.
#[verifier::spinoff_prover]
pub proof fn lemma_maps(j: formal::Json, of: formal::Json, set: Seq<(String, Term)>)
    requires
        is_node(j, "map"@, seq![("input"@, of), ("set"@, each_pair(set))]),
    ensures
        maps(j, of, sets(set), None, no_names()),
{
    assert forall|p: means::Plan| #[trigger] says_plan(j, p) implies (p matches means::Plan::Map {
        input,
        set: made,
        keep,
        drop,
    } && says_plan(of, *input) && keep is None && drop == no_names() && made.len() == set.len()
        && forall|i: int|
        0 <= i < made.len() ==> (#[trigger] made[i]).0 == sets(set)[i].0 && says_term(
            sets(set)[i].1,
            made[i].1,
        )) by {
        reveal_strlit("node");
        reveal_strlit("input");
        reveal_strlit("set");
        reveal_strlit("keep");
        reveal_strlit("keep_like");
        reveal_strlit("drop");
        reveal_strlit("drop_like");
        let members = seq![("input"@, of), ("set"@, each_pair(set))];
        assert("node"@[0] == 'n' && "keep"@[0] == 'k' && "drop"@[0] == 'd');
        lemma_node(j, "map"@, members);
        assert(members[0].0 == "input"@ && members[1].0 == "set"@);
        assert(get(j, "input"@) == Some(of));
        assert(get(j, "set"@) == Some(each_pair(set)));
        assert(get(j, "keep"@) is None);
        assert(get(j, "keep_like"@) is None);
        assert(get(j, "drop"@) is None);
        assert(get(j, "drop_like"@) is None);
        lemma_map_says(j, p);
        lemma_pairs(p, set);
        assert(p->Map_drop.names =~= Seq::empty() && p->Map_drop.like =~= Seq::empty());
    }
}

/// The names in a list of texts.
proof fn lemma_texts(of: Seq<String>)
    ensures
        form::names(each(of)) matches Some(names) ==> names == texts_of(of),
{
    if let Some(names) = form::names(each(of)) {
        assert forall|i: int| 0 <= i < of.len() implies names[i] == #[trigger] of[i]@ by {
            assert(each(of)->List_0[i] == of[i].formal());
        }
        assert(names =~= texts_of(of));
    }
}

/// The words of a `map` are seven.
proof fn lemma_words()
    ensures
        "input"@ != "node"@ && "set"@ != "node"@ && "input"@ != "set"@,
        "keep"@ != "node"@ && "keep"@ != "input"@ && "keep"@ != "set"@,
        "keep_like"@ != "node"@ && "keep_like"@ != "input"@ && "keep_like"@ != "set"@,
        "keep_like"@ != "keep"@,
        "drop"@ != "node"@ && "drop"@ != "input"@ && "drop"@ != "set"@,
        "drop"@ != "keep"@ && "drop"@ != "keep_like"@,
        "drop_like"@ != "node"@ && "drop_like"@ != "input"@ && "drop_like"@ != "set"@,
        "drop_like"@ != "keep"@ && "drop_like"@ != "keep_like"@ && "drop_like"@ != "drop"@,
{
    reveal_strlit("node");
    reveal_strlit("input");
    reveal_strlit("set");
    reveal_strlit("keep");
    reveal_strlit("keep_like");
    reveal_strlit("drop");
    reveal_strlit("drop_like");
    assert("input"@.len() == 5 && "node"@.len() == 4 && "set"@.len() == 3 && "keep"@.len() == 4);
    assert("node"@[0] == 'n' && "keep"@[0] == 'k' && "drop"@[0] == 'd');
    assert("keep_like"@.len() == 9 && "drop_like"@.len() == 9 && "keep_like"@[0] == 'k'
        && "drop_like"@[0] == 'd');
}

/// What a `map` that keeps some columns alone is read as.
#[verifier::spinoff_prover]
pub proof fn lemma_maps_keeping(
    j: formal::Json,
    of: formal::Json,
    set: Seq<(String, Term)>,
    keep: Seq<String>,
    like: Seq<String>,
)
    requires
        is_node(
            j,
            "map"@,
            if like.len() == 0 {
                seq![("input"@, of), ("set"@, each_pair(set)), ("keep"@, each(keep))]
            } else {
                seq![
                    ("input"@, of),
                    ("set"@, each_pair(set)),
                    ("keep"@, each(keep)),
                    ("keep_like"@, each(like)),
                ]
            },
        ),
    ensures
        maps(
            j,
            of,
            sets(set),
            Some(means::Naming { names: texts_of(keep), like: texts_of(like) }),
            no_names(),
        ),
{
    let naming = means::Naming { names: texts_of(keep), like: texts_of(like) };
    assert forall|p: means::Plan| #[trigger] says_plan(j, p) implies (p matches means::Plan::Map {
        input,
        set: made,
        keep: k,
        drop,
    } && says_plan(of, *input) && k == Some(naming) && drop == no_names() && made.len() == set.len()
        && forall|i: int|
        0 <= i < made.len() ==> (#[trigger] made[i]).0 == sets(set)[i].0 && says_term(
            sets(set)[i].1,
            made[i].1,
        )) by {
        lemma_words();
        let less = seq![("input"@, of), ("set"@, each_pair(set)), ("keep"@, each(keep))];
        let members = if like.len() == 0 {
            less
        } else {
            seq![less[0], less[1], less[2], ("keep_like"@, each(like))]
        };
        lemma_node(j, "map"@, members);
        assert(members[0].0 == "input"@ && members[1].0 == "set"@ && members[2].0 == "keep"@);
        assert(get(j, "input"@) == Some(of));
        assert(get(j, "set"@) == Some(each_pair(set)));
        assert(get(j, "keep"@) == Some(each(keep)));
        if like.len() == 0 {
            assert(get(j, "keep_like"@) is None);
            assert(texts_of(like) =~= Seq::empty());
        } else {
            assert(members[3].0 == "keep_like"@);
            assert(get(j, "keep_like"@) == Some(each(like)));
        }
        assert(get(j, "drop"@) is None);
        assert(get(j, "drop_like"@) is None);
        lemma_map_says(j, p);
        lemma_pairs(p, set);
        lemma_texts(keep);
        lemma_texts(like);
        assert(p->Map_drop.names =~= Seq::empty() && p->Map_drop.like =~= Seq::empty());
        if like.len() == 0 {
            assert(p->Map_keep->0.like =~= Seq::empty());
        }
    }
}

/// What a `map` that takes some columns away is read as.
#[verifier::spinoff_prover]
pub proof fn lemma_maps_dropping(
    j: formal::Json,
    of: formal::Json,
    drop: Seq<String>,
    like: Seq<String>,
)
    requires
        is_node(
            j,
            "map"@,
            if like.len() == 0 {
                seq![
                    ("input"@, of),
                    ("set"@, each_pair(Seq::<(String, Term)>::empty())),
                    ("drop"@, each(drop)),
                ]
            } else {
                seq![
                    ("input"@, of),
                    ("set"@, each_pair(Seq::<(String, Term)>::empty())),
                    ("drop"@, each(drop)),
                    ("drop_like"@, each(like)),
                ]
            },
        ),
    ensures
        maps(
            j,
            of,
            Seq::empty(),
            None,
            means::Naming { names: texts_of(drop), like: texts_of(like) },
        ),
{
    let naming = means::Naming { names: texts_of(drop), like: texts_of(like) };
    let set = Seq::<(String, Term)>::empty();
    assert forall|p: means::Plan| #[trigger] says_plan(j, p) implies (p matches means::Plan::Map {
        input,
        set: made,
        keep: k,
        drop: d,
    } && says_plan(of, *input) && k is None && d == naming && made.len() == 0) by {
        lemma_words();
        let less = seq![("input"@, of), ("set"@, each_pair(set)), ("drop"@, each(drop))];
        let members = if like.len() == 0 {
            less
        } else {
            seq![less[0], less[1], less[2], ("drop_like"@, each(like))]
        };
        lemma_node(j, "map"@, members);
        assert(members[0].0 == "input"@ && members[1].0 == "set"@ && members[2].0 == "drop"@);
        assert(get(j, "input"@) == Some(of));
        assert(get(j, "set"@) == Some(each_pair(set)));
        assert(get(j, "drop"@) == Some(each(drop)));
        if like.len() == 0 {
            assert(get(j, "drop_like"@) is None);
            assert(texts_of(like) =~= Seq::empty());
        } else {
            assert(members[3].0 == "drop_like"@);
            assert(get(j, "drop_like"@) == Some(each(like)));
        }
        assert(get(j, "keep"@) is None);
        assert(get(j, "keep_like"@) is None);
        lemma_map_says(j, p);
        lemma_pairs(p, set);
        lemma_texts(drop);
        lemma_texts(like);
        if like.len() == 0 {
            assert(p->Map_drop.like =~= Seq::empty());
        }
    }
}

/// What a `map` sets, as it is written.
pub proof fn lemma_pairs(p: means::Plan, set: Seq<(String, Term)>)
    requires
        p matches means::Plan::Map { set: made, .. } && pairs_say(each_pair(set), made),
    ensures
        p matches means::Plan::Map { set: made, .. } && made.len() == set.len() && forall|i: int|
            0 <= i < made.len() ==> (#[trigger] made[i]).0 == sets(set)[i].0 && says_term(
                sets(set)[i].1,
                made[i].1,
            ),
{
    if let means::Plan::Map { set: made, .. } = p {
        let all = each_pair(set)->List_0;
        assert forall|i: int| 0 <= i < made.len() implies (#[trigger] made[i]).0 == sets(set)[i].0
            && says_term(sets(set)[i].1, made[i].1) by {
            assert(all[i] == pair(set[i]));
        }
    }
}

/// What a `map` makes of a row, where its terms have these values.
pub open spec fn made_row(
    row: Record,
    set: Seq<(Text, formal::Json)>,
    keep: Option<means::Naming>,
    drop: means::Naming,
    values: Seq<Value>,
) -> Record {
    over(staying(row, keep, drop), Seq::new(set.len(), |k: int| (set[k].0, values[k])))
}

/// Whether a column stays.
pub open spec fn stays(keep: Option<means::Naming>, drop: means::Naming, name: Text) -> bool {
    !names_it(drop, name) && match keep {
        Some(of) => names_it(of, name),
        None => true,
    }
}

/// With nothing to keep alone and nothing to drop, every column stays.
pub proof fn lemma_all_stay()
    ensures
        forall|name: Text| #[trigger] stays(None, no_names(), name),
{
}

/// What stands under each name of such a row: what is set, and else what stays.
pub proof fn lemma_made_row(
    row: Record,
    set: Seq<(Text, formal::Json)>,
    keep: Option<means::Naming>,
    drop: means::Naming,
    values: Seq<Value>,
)
    requires
        is_plain_row(row),
        forall|i: int, j: int|
            0 <= i < j < set.len() ==> (#[trigger] set[i]).0 != (#[trigger] set[j]).0,
        forall|i: int| 0 <= i < set.len() ==> is_flat(one(#[trigger] values[i])),
    ensures
        is_plain_row(made_row(row, set, keep, drop, values)),
        forall|i: int|
            0 <= i < set.len() ==> cell(
                made_row(row, set, keep, drop, values),
                (#[trigger] set[i]).0,
            ) == values[i],
        forall|n: Text|
            (forall|i: int| 0 <= i < set.len() ==> (#[trigger] set[i]).0 != n) ==> #[trigger] cell(
                made_row(row, set, keep, drop, values),
                n,
            ) == if stays(keep, drop, n) {
                cell(row, n)
            } else {
                Value::Missing
            },
{
    let left = |c: (Text, Value)| stays(keep, drop, c.0);
    let same = |c: (Text, Value)|
        !names_it(drop, c.0) && match keep {
            Some(of) => names_it(of, c.0),
            None => true,
        };
    super::cells::lemma_same_filter(row, left, same);
    assert(staying(row, keep, drop) == row.filter(left));
    lemma_left_row(row, left);
    lemma_over_cells(row.filter(left), set, values, set.len());
    assert(Seq::new(set.len(), |k: int| (set[k].0, values[k])) =~= written(set, values, set.len()));
}

/// The first `n` columns that are set.
spec fn written(set: Seq<(Text, formal::Json)>, values: Seq<Value>, n: nat) -> Record {
    Seq::new(n, |k: int| (set[k].0, values[k]))
}

proof fn lemma_over_cells(row: Record, set: Seq<(Text, formal::Json)>, values: Seq<Value>, n: nat)
    requires
        n <= set.len(),
        is_plain_row(row),
        forall|i: int, j: int|
            0 <= i < j < set.len() ==> (#[trigger] set[i]).0 != (#[trigger] set[j]).0,
        forall|i: int| 0 <= i < set.len() ==> is_flat(one(#[trigger] values[i])),
    ensures
        is_plain_row(over(row, written(set, values, n))),
        forall|i: int|
            0 <= i < n ==> cell(over(row, written(set, values, n)), (#[trigger] set[i]).0)
                == values[i],
        forall|name: Text|
            (forall|i: int| 0 <= i < n ==> (#[trigger] set[i]).0 != name) ==> #[trigger] cell(
                over(row, written(set, values, n)),
                name,
            ) == cell(row, name),
    decreases n,
{
    let all = written(set, values, n);
    if n > 0 {
        let m = (n - 1) as nat;
        lemma_over_cells(row, set, values, m);
        assert(all.drop_last() =~= written(set, values, m));
        let before = over(row, all.drop_last());
        lemma_written(before, set[n - 1].0, values[n - 1]);
        assert forall|i: int| 0 <= i < n implies cell(over(row, all), (#[trigger] set[i]).0)
            == values[i] by {
            if i < n - 1 {
                assert(set[i].0 != set[n - 1].0);
            }
        }
        assert forall|name: Text|
            (forall|i: int| 0 <= i < n ==> (#[trigger] set[i]).0 != name) implies #[trigger] cell(
            over(row, all),
            name,
        ) == cell(row, name) by {
            assert(set[n - 1].0 != name);
            assert(forall|i: int| 0 <= i < m ==> (#[trigger] set[i]).0 != name);
        }
    }
}

/// A `map` whose terms are worth these values makes these rows.
pub(in crate::spl) proof fn lemma_maps_made(
    me: Lowering,
    from: Table,
    to: Table,
    may: spec_fn(Ground, Flow) -> bool,
    terms: Seq<Term>,
    set: Seq<(Text, formal::Json)>,
    keep: Option<means::Naming>,
    drop: means::Naming,
    values: spec_fn(Ground, Record) -> Seq<Value>,
    made: spec_fn(Ground, Record) -> Record,
)
    requires
        maps(to.plan.formal(), from.plan.formal(), set, keep, drop),
        terms.len() == set.len(),
        forall|i: int| 0 <= i < set.len() ==> (#[trigger] set[i]).1 == terms[i].formal(),
        forall|w: World, here: Scope, i: int|
            has_plans(w, names(me)) && is_row(ground(w), me.whole(), cols_of(from), here.row)
                && is_among(may, ground(w), cols_of(from), here.row) && 0 <= i < terms.len()
                ==> #[trigger] worth(w, terms[i], here, values(ground(w), here.row)[i]),
        forall|g: Ground, row: Record| #[trigger]
            made(g, row) == made_row(row, set, keep, drop, values(g, row)),
    ensures
        forall|p: means::Plan| #[trigger]
            says_plan(to.plan.formal(), p) ==> is_mapped(me, from, to, may, made, p),
{
    assert forall|p: means::Plan| #[trigger] says_plan(to.plan.formal(), p) implies is_mapped(
        me,
        from,
        to,
        may,
        made,
        p,
    ) by {
        if let means::Plan::Map { input, set: pairs, keep: k, drop: d } = p {
            assert forall|w: World, here: Scope, i: int|
                has_plans(w, names(me)) && is_row(ground(w), me.whole(), cols_of(from), here.row)
                    && is_among(may, ground(w), cols_of(from), here.row) && 0 <= i
                    < pairs.len() implies #[trigger] gives(
                w,
                pairs[i].1,
                here,
                values(ground(w), here.row)[i],
            ) by {
                assert(worth(w, terms[i], here, values(ground(w), here.row)[i]));
                assert(pairs[i].0 == set[i].0 && says_term(set[i].1, pairs[i].1));
            }
            assert forall|g: Ground, row: Record| #[trigger]
                made(g, row) == set_on(row, pairs, k, d, values(g, row)) by {
                let v = values(g, row);
                assert(Seq::new(set.len(), |k: int| (set[k].0, v[k])) =~= Seq::new(
                    pairs.len(),
                    |k: int| (pairs[k].0, v[k]),
                ));
            }
            assert(cells_made(me, from, may, made, pairs, k, d, values));
        }
    }
}

} // verus!
