//! `readFile()` of lookup files, with the columns it keeps named: a reference to each
//! file, one behind another where there are several, and a `map` that keeps the columns.
//! A `limit` is asked of the vendor whole, since the rows of a reference have no order
//! that says which are the first. Every other case is left to the code behind the entry.

use opentide_core::ByteSpan;
use opentide_cql::reading::{Arg, Call};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Scope, Tuple, each_row as env_each_row, is_order};
#[cfg(verus_keep_ghost)]
use opentide_semantics::equation::{map_is, reference_is};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{World, table};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::nodes::{names_it, staying, stored, unbacked};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value, own, value_at};
use vstd::prelude::*;

use super::super::super::names::Names;
#[cfg(verus_keep_ghost)]
use super::super::super::names::texts_of;
#[cfg(verus_keep_ghost)]
use super::super::super::stages::read::calls::is_box;
use super::super::super::steps::folds::grouped_columns;
use super::super::super::steps::written::{
    each_once, given, items_in, names_written, text_written,
};
use super::super::super::{Flow, Lowerer};
#[cfg(verus_keep_ghost)]
use super::super::chain::staged;
use super::created::is_source;
use super::tables::each_name_once;
#[cfg(verus_keep_ghost)]
use super::tables::has_name;
use crate::form::Plan;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::placed;
#[cfg(verus_keep_ghost)]
use crate::told::plans::has_all;

#[cfg(verus_keep_ghost)]
use super::super::super::flow::chain::lemma_behind_closed;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::layouts::{lemma_seen, seems, seen};
#[cfg(verus_keep_ghost)]
use super::super::super::flow::maps::{lemma_projects, lemma_then_holds, says_map};
#[cfg(verus_keep_ghost)]
use super::super::super::flow::orders::lemma_is_order;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::{
    May, Shape, Stage, alike, all_alike, arranged, behind, event_of, events, fit, flows, in_turn,
    sits, text_files,
};
#[cfg(verus_keep_ghost)]
use super::super::super::meaning::{Layout, args_of, argument, column_of, items_of};
#[cfg(verus_keep_ghost)]
use super::super::super::stages::arrays::in_any_order;
#[cfg(verus_keep_ghost)]
use super::super::super::stages::joins::{Include, file_row, only};
#[cfg(verus_keep_ghost)]
use super::super::super::stages::read::columns::{
    items_given, names_given, of_parameters, once_each, rows_asked, spelled,
};
#[cfg(verus_keep_ghost)]
use super::super::super::stages::read::joins::{
    defined_table, file_rows, join_means, named_rows, named_text, once_but, read_file_says,
    read_stage,
};
#[cfg(verus_keep_ghost)]
use super::super::super::stages::{Event, Events};
#[cfg(verus_keep_ghost)]
use super::super::super::{flow::text_files as files_are_text, lemma_plans_files};
#[cfg(verus_keep_ghost)]
use super::created::lemma_some_events;
#[cfg(verus_keep_ghost)]
use super::self_filtered_lemmas::lemma_items_once;
#[cfg(verus_keep_ghost)]
use crate::lookup::lemma_reference;
#[cfg(verus_keep_ghost)]
use crate::made::nodes::{is_node, lemma_union_says};
#[cfg(verus_keep_ghost)]
use crate::made::{each, says_plan};
#[cfg(verus_keep_ghost)]
use crate::told::plans::{Ground, Names as Plans, ground, has_plans, lemma_node, table_of};
#[cfg(verus_keep_ghost)]
use crate::told::windows::{input_table, input_tables, lemma_union_tells};

verus! {

// ---- The stage and the rows
/// The stage of `readFile()` of lookup files.
spec fn files_stage(files: Seq<Text>, include: Seq<Text>) -> Stage {
    in_any_order(
        read_stage(files.map_values(|f: Text| file_rows(f)), Include::Only(include), None),
    )
}

/// The records of each file, as a module holds them.
spec fn records(env: Env, files: Seq<Text>) -> Seq<Seq<Record>> {
    files.map_values(|f: Text| (env.references)(f).map_values(|r: Record| stored(r)))
}

/// The event that a record is, before any column is left out.
spec fn row_event(row: Record) -> Event {
    |name: Text|
        if name.len() == 0 {
            Value::Map(row)
        } else {
            value_at(row, name)
        }
}

/// The columns named, and no pattern.
spec fn naming(names: Seq<Text>) -> means::Naming {
    means::Naming { names, like: Seq::empty() }
}

/// A record with only the columns named.
spec fn kept(row: Record, names: Seq<Text>) -> Record {
    staying(row, Some(naming(names)), naming(Seq::empty()))
}

/// Whether every field of a record is one text, or missing.
spec fn texts_only(row: Record) -> bool {
    forall|c: Text| (#[trigger] value_at(row, c)) is Str || value_at(row, c) is Missing
}

// ---- The plans
/// Whether a plan is read as the reference to a file.
spec fn reads(j: formal::Json, file: Text) -> bool {
    forall|p: means::Plan| #[trigger]
        says_plan(j, p) ==> (p matches means::Plan::Reference { name, .. } && name == file)
}

/// Whether a plan gives the records of some files, one file behind another.
spec fn gathers(j: formal::Json, files: Seq<Text>) -> bool {
    forall|w: World, p: means::Plan, at: Scope|
        says_plan(j, p) ==> #[trigger] table(w, p, at) == Ok::<_, opentide_semantics::env::Stop>(
            unbacked(records(w.env, files).flatten()),
        )
}

proof fn lemma_one_gathers(j: formal::Json, file: Text)
    requires
        reads(j, file),
    ensures
        gathers(j, seq![file]),
{
    assert forall|w: World, p: means::Plan, at: Scope| says_plan(j, p) implies #[trigger] table(
        w,
        p,
        at,
    ) == Ok::<_, opentide_semantics::env::Stop>(
        unbacked(records(w.env, seq![file]).flatten()),
    ) by {
        reference_is(w, p, at);
        let of = records(w.env, seq![file]);
        of.lemma_flatten_one_element();
        assert(of[0] =~= (w.env.references)(file).map_values(|row: Record| stored(row)));
    }
}

/// Tables of records are flattened as the records are.
proof fn lemma_flatten_mapped<A, B>(of: Seq<Seq<A>>, to: spec_fn(A) -> B)
    ensures
        of.map_values(|s: Seq<A>| s.map_values(to)).flatten() == of.flatten().map_values(to),
    decreases of.len(),
{
    let all = of.map_values(|s: Seq<A>| s.map_values(to));
    if of.len() > 0 {
        lemma_flatten_mapped(of.drop_first(), to);
        assert(all.drop_first() =~= of.drop_first().map_values(|s: Seq<A>| s.map_values(to)));
        assert(all.flatten() =~= of.flatten().map_values(to));
    } else {
        assert(all.flatten() =~= of.flatten().map_values(to));
    }
}

/// What holds of each of each holds of all of them.
proof fn lemma_flatten_all<A>(of: Seq<Seq<A>>, holds: spec_fn(A) -> bool)
    requires
        forall|i: int, k: int|
            0 <= i < of.len() && 0 <= k < of[i].len() ==> holds(#[trigger] of[i][k]),
    ensures
        forall|k: int| 0 <= k < of.flatten().len() ==> holds(#[trigger] of.flatten()[k]),
    decreases of.len(),
{
    if of.len() > 0 {
        assert forall|i: int, k: int|
            0 <= i < of.drop_first().len() && 0 <= k < of.drop_first()[i].len() implies holds(
            #[trigger] of.drop_first()[i][k],
        ) by {
            assert(of.drop_first()[i] == of[i + 1]);
        }
        lemma_flatten_all(of.drop_first(), holds);
        assert forall|k: int| 0 <= k < of.flatten().len() implies holds(
            #[trigger] of.flatten()[k],
        ) by {
            if k >= of.first().len() {
                assert(of.flatten()[k] == of.drop_first().flatten()[k - of.first().len()]);
            } else {
                assert(of.flatten()[k] == of[0][k]);
            }
        }
    }
}

/// A `union` of references gives the records of their files.
proof fn lemma_all_gather(j: formal::Json, parts: Seq<formal::Json>, files: Seq<Text>)
    requires
        is_node(j, "union"@, seq![("inputs"@, formal::Json::List(parts))]),
        parts.len() == files.len(),
        forall|i: int| 0 <= i < parts.len() ==> reads(#[trigger] parts[i], files[i]),
    ensures
        gathers(j, files),
{
    reveal_strlit("inputs");
    reveal_strlit("node");
    reveal_strlit("tag");
    let of = seq![("inputs"@, formal::Json::List(parts))];
    assert("inputs"@.len() == 6 && "node"@.len() == 4 && "tag"@.len() == 3);
    lemma_node(j, "union"@, of);
    assert(of[0].0 == "inputs"@);
    assert(opentide_semantics::canonical::get(j, "tag"@) is None);
    assert forall|w: World, p: means::Plan, at: Scope| says_plan(j, p) implies #[trigger] table(
        w,
        p,
        at,
    ) == Ok::<_, opentide_semantics::env::Stop>(unbacked(records(w.env, files).flatten())) by {
        lemma_union_says(j, p);
        if let means::Plan::Union { inputs, .. } = p {
            let all = records(w.env, files);
            assert forall|i: int| 0 <= i < inputs.len() implies #[trigger] input_table(
                w,
                inputs,
                at,
                i,
            ) == Ok::<_, opentide_semantics::env::Stop>(unbacked(all[i])) by {
                assert(says_plan(parts[i], inputs[i]));
                assert(reads(parts[i], files[i]));
                reference_is(w, inputs[i], at.part(i as nat));
                assert(all[i] =~= (w.env.references)(files[i]).map_values(
                    |row: Record| stored(row),
                ));
            }
            lemma_union_tells(w, p, at);
            let tuple = |row: Record| Tuple { row, behind: Set::empty() };
            lemma_flatten_mapped(all, tuple);
            assert(input_tables(w, inputs, at) =~= all.map_values(
                |s: Seq<Record>| s.map_values(tuple),
            )) by {
                assert forall|i: int| 0 <= i < inputs.len() implies #[trigger] input_tables(
                    w,
                    inputs,
                    at,
                )[i] == all[i].map_values(tuple) by {
                    assert(input_table(w, inputs, at, i) == Ok::<_, opentide_semantics::env::Stop>(
                        unbacked(all[i]),
                    ));
                    assert(unbacked(all[i]) =~= all[i].map_values(tuple));
                }
            }
            assert(unbacked(all.flatten()) =~= all.flatten().map_values(tuple));
        }
    }
}

/// Where every row gives one, the rows are those.
proof fn lemma_each_gives<T>(
    n: nat,
    f: spec_fn(int) -> opentide_semantics::env::Fate<Seq<T>>,
    to: spec_fn(int) -> T,
)
    requires
        forall|i: int|
            0 <= i < n ==> #[trigger] f(i) == Ok::<Seq<T>, opentide_semantics::env::Stop>(
                seq![to(i)],
            ),
    ensures
        env_each_row(n, f) == Ok::<Seq<T>, opentide_semantics::env::Stop>(Seq::new(n, to)),
    decreases n,
{
    reveal_with_fuel(env_each_row, 1);
    if n > 0 {
        lemma_each_gives((n - 1) as nat, f, to);
        assert(f(n - 1) == Ok::<Seq<T>, opentide_semantics::env::Stop>(seq![to(n - 1)]));
        assert(Seq::new((n - 1) as nat, to) + seq![to(n - 1)] =~= Seq::new(n, to));
    } else {
        assert(Seq::new(n, to) =~= Seq::empty());
    }
}

/// A `map` that sets nothing and keeps some columns gives every row with those.
proof fn lemma_keeps(
    j: formal::Json,
    input: formal::Json,
    names: Seq<Text>,
    files: Seq<Text>,
    w: World,
    p: means::Plan,
    at: Scope,
)
    requires
        says_plan(j, p),
        says_map(p, input, Seq::empty(), Some(names), Seq::empty()),
        gathers(input, files),
    ensures
        table(w, p, at) == Ok::<_, opentide_semantics::env::Stop>(
            unbacked(records(w.env, files).flatten().map_values(|r: Record| kept(r, names))),
        ),
{
    map_is(w, p, at);
    if let means::Plan::Map { input: q, set, keep, drop } = p {
        let all = records(w.env, files).flatten();
        assert(table(w, *q, at.part(0)) == Ok::<_, opentide_semantics::env::Stop>(unbacked(all)));
        let sets = opentide_semantics::meaning::sets(w, set);
        assert(set.len() == 0);
        assert(sets.len() == 0) by {
            reveal(opentide_semantics::meaning::sets);
        }
        reveal(opentide_semantics::nodes::map);
        let rows = unbacked(all);
        let to = |i: int| Tuple { row: kept(all[i], names), behind: Set::empty() };
        let here = at.part(9);
        let f = |i: int|
            {
                let t = rows[i];
                match opentide_semantics::keys::read_all(
                    sets.map_values(|s: (Text, opentide_semantics::keys::Reads)| s.1),
                    here.on(i as nat, t.row),
                ) {
                    Err(stop) => Err(stop),
                    Ok(values) => Ok(
                        seq![
                            Tuple {
                                row: opentide_semantics::value::over(
                                    staying(t.row, keep, drop),
                                    Seq::new(sets.len(), |k: int| (sets[k].0, values[k])),
                                ),
                                ..t
                            },
                        ],
                    ),
                }
            };
        assert forall|i: int| 0 <= i < rows.len() implies #[trigger] f(i) == Ok::<
            Seq<Tuple>,
            opentide_semantics::env::Stop,
        >(seq![to(i)]) by {
            let terms = sets.map_values(|s: (Text, opentide_semantics::keys::Reads)| s.1);
            assert(terms.len() == 0);
            let reads = opentide_semantics::keys::read_all(terms, here.on(i as nat, rows[i].row));
            assert(reads is Ok && reads->Ok_0 =~= Seq::empty()) by {
                reveal_with_fuel(opentide_semantics::env::each, 1);
            }
            assert(Seq::new(sets.len(), |k: int| (sets[k].0, reads->Ok_0[k])) =~= Seq::empty());
            assert(keep == Some(naming(names)));
            assert(drop == naming(Seq::empty()));
            reveal_with_fuel(opentide_semantics::value::over, 1);
        }
        lemma_each_gives(rows.len(), f, to);
        assert(nodes_map_is(rows, sets, keep, drop, here, f));
        assert(Seq::new(rows.len(), to) =~= unbacked(
            all.map_values(|r: Record| kept(r, names)),
        ));
    }
}

/// `nodes::map` is the rows that `f` gives for each row.
spec fn nodes_map_is(
    rows: opentide_semantics::env::Table,
    sets: opentide_semantics::keys::Sets,
    keep: Option<means::Naming>,
    drop: means::Naming,
    at: Scope,
    f: spec_fn(int) -> opentide_semantics::env::Fate<Seq<Tuple>>,
) -> bool {
    opentide_semantics::nodes::map(rows, sets, keep, drop, at) == env_each_row(rows.len(), f)
}

// ---- The rows
/// A record with only the columns named is a sound row, and is the record's event with
/// those columns.
proof fn lemma_kept_row(g: Ground, query: Text, cols: Layout, row: Record, names: Seq<Text>)
    requires
        texts_only(row),
        cols.elements == Map::<Text, Text>::empty(),
        cols.made == names.to_set(),
        cols.numbers == Set::<Text>::empty(),
        cols.lists == Set::<Text>::empty(),
        cols.changed,
        cols.no_time,
        forall|i: int|
            0 <= i < names.len() ==> (#[trigger] names[i]).len() > 0 && names[i][0] != '$',
    ensures
        super::super::super::flow::sound(g, query, cols, kept(row, names)),
        alike(
            only(row_event(row), Include::Only(names)),
            event_of(g, query, cols, kept(row, names)),
        ),
{
    let y = kept(row, names);
    assert forall|c: Text| #[trigger] value_at(y, c) == (if names.contains(c) {
        value_at(row, c)
    } else {
        Value::Missing
    }) by {
        lemma_then_holds(
            row,
            Seq::empty(),
            Seq::empty(),
            Seq::empty(),
            Some(names),
            Seq::empty(),
            c,
        );
        reveal_with_fuel(opentide_semantics::value::over, 1);
    }
    reveal_strlit("$time");
    reveal_strlit("$arrived");
    reveal_strlit("$id");
    assert forall|c: Text| c.len() > 0 && c[0] == '$' implies !names.contains(c) by {
        if names.contains(c) {
            let i = names.index_of(c);
            assert(names[i] == c);
        }
    }
    assert(value_at(y, "$time"@) is Missing);
    assert(value_at(y, "$arrived"@) is Missing);
    assert(seems(cols, y));
    lemma_seen(g, query, cols, y);
    assert forall|name: Text| name.len() > 0 implies #[trigger] only(
        row_event(row),
        Include::Only(names),
    )(name) == event_of(g, query, cols, y)(name) by {
        assert(event_of(g, query, cols, y)(name) == seen(cols, y, name));
        let c = column_of(name);
        assert(array_is_none(cols, name));
        reveal_strlit("@timestamp");
        reveal_strlit("@ingesttimestamp");
        reveal_strlit("@id");
        if name[0] == '$' {
            assert(c[0] == '$' && c[1] == '$');
            assert(!names.contains(c));
            assert(!names.contains(name));
        } else {
            assert(c == name);
        }
        assert(cols.made.contains(c) <==> names.contains(c));
    }
}

spec fn array_is_none(cols: Layout, name: Text) -> bool {
    super::super::super::flow::layouts::array_of(cols, name) is None
}

/// The flow of the rows of the files.
proof fn lemma_read_flows(
    j: formal::Json,
    inner: formal::Json,
    old_j: formal::Json,
    plans: Plans,
    s: Shape,
    t: Shape,
    was: May,
    files: Seq<Text>,
    names: Seq<Text>,
    include: Seq<Text>,
)
    requires
        flows(old_j, plans, s, was),
        exists|p: means::Plan| #[trigger] says_plan(old_j, p),
        forall|g: Ground| #[trigger] (plans.given)(g) ==> text_files(g),
        forall|p: means::Plan| #[trigger]
            says_plan(j, p) ==> says_map(p, inner, Seq::empty(), Some(names), Seq::empty()),
        gathers(inner, files),
        forall|c: Text| include.contains(c) <==> names.contains(c),
        forall|i: int|
            0 <= i < names.len() ==> (#[trigger] names[i]).len() > 0 && names[i][0] != '$',
        t.cols.elements == Map::<Text, Text>::empty(),
        t.cols.made == names.to_set(),
        t.cols.numbers == Set::<Text>::empty(),
        t.cols.lists == Set::<Text>::empty(),
        t.cols.changed,
        t.cols.no_time,
        forall|g: Ground, a: Record, b: Record| #[trigger] (t.by)(g, a, b),
        forall|g: Ground, row: Record| #[trigger] (t.also)(g, row),
    ensures
        flows(j, plans, t, behind(was, files_stage(files, include))),
{
    let stage = files_stage(files, include);
    let may = behind(was, stage);
    reveal(table_of);
    assert forall|w: World, p: means::Plan, at: Scope|
        has_plans(w, plans) && #[trigger] says_plan(j, p) implies (#[trigger] table(
        w,
        p,
        at,
    ) matches Ok(given) && sits(ground(w), t, may, given)) by {
        let g = ground(w);
        lemma_keeps(j, inner, names, files, w, p, at);
        let of = records(w.env, files);
        let all = of.flatten();
        let given = unbacked(all.map_values(|r: Record| kept(r, names)));
        assert((plans.given)(g));
        reveal(text_files);
        assert forall|i: int, k: int| 0 <= i < of.len() && 0 <= k < of[i].len() implies texts_only(
            #[trigger] of[i][k],
        ) by {
            let file = (w.env.references)(files[i]);
            assert(of[i][k] == stored(file[k]));
        }
        lemma_flatten_all(of, |r: Record| texts_only(r));
        assert forall|i: int| 0 <= i < given.len() implies fit(g, t, (#[trigger] given[i]).row) by {
            assert(texts_only(all[i]));
            lemma_kept_row(g, t.query, t.cols, all[i], names);
        }
        let same = Seq::new(given.len(), |i: int| i);
        assert forall|x: int| #[trigger] same.contains(x) <==> 0 <= x < given.len() by {
            if 0 <= x < given.len() {
                assert(same[x] == x);
            }
        }
        lemma_is_order(same, given.len());
        assert(in_turn(g, t.by, given, same)) by {
            assert forall|i: int, k: int| 0 <= i < k < same.len() implies (t.by)(
                g,
                given[#[trigger] same[i]].row,
                given[#[trigger] same[k]].row,
            ) by {}
        }
        lemma_some_events(w, at, old_j, plans, s, was);
        let before = choose|before: Events| #[trigger] was(g, before);
        let parts = of.map_values(|of: Seq<Record>| of.map_values(|r: Record| row_event(r)));
        let from = files.map_values(|f: Text| (w.env.references)(f).map_values(
            |r: Record| file_row(r),
        ));
        assert(from =~= parts) by {
            assert forall|i: int| 0 <= i < files.len() implies #[trigger] from[i] == parts[i] by {
                let file = (w.env.references)(files[i]);
                assert forall|k: int| 0 <= k < file.len() implies #[trigger] from[i][k]
                    == parts[i][k] by {
                    assert(file_row(file[k]) =~= row_event(stored(file[k])));
                }
                assert(from[i] =~= parts[i]);
            }
        }
        lemma_flatten_mapped(of, |r: Record| row_event(r));
        let made = all.map_values(|r: Record| only(row_event(r), Include::Only(include)));
        assert(from.flatten().map_values(|row: Event| only(row, Include::Only(include)))
            =~= made);
        assert forall|order: Seq<int>| #[trigger] in_turn(g, t.by, given, order) implies may(
            g,
            arranged(events(g, t, given), order),
        ) by {
            let after = arranged(events(g, t, given), order);
            let out = super::super::super::stages::arrays::reordered(made, order);
            let tables = files.map_values(|f: Text| file_rows(f));
            let read = read_stage(tables, Include::Only(include), None);
            let taken = Seq::new(before.len(), |i: int| i);
            assert forall|x: int| #[trigger] taken.contains(x) <==> 0 <= x < before.len() by {
                if 0 <= x < before.len() {
                    assert(taken[x] == x);
                }
            }
            lemma_is_order(taken, before.len());
            let turned = super::super::super::stages::arrays::reordered(before, taken);
            assert(read(g, turned, made)) by {
                assert(super::super::super::stages::read::joins::all_rows(g, tables, from)) by {
                    assert forall|i: int| 0 <= i < tables.len() implies (#[trigger] tables[i])(
                        g,
                        from[i],
                    ) by {}
                }
                assert(super::super::super::stages::joins::read_file(
                    rows_asked(g),
                    turned,
                    from,
                    Include::Only(include),
                    None,
                    made,
                ));
            }
            assert(is_order(order, made.len()));
            assert(stage(g, before, out));
            assert(all_alike(out, after)) by {
                assert forall|i: int| 0 <= i < out.len() implies alike(
                    #[trigger] out[i],
                    #[trigger] after[i],
                ) by {
                    let k = order[i];
                    assert(0 <= k < all.len());
                    assert(texts_only(all[k]));
                    lemma_kept_row(g, t.query, t.cols, all[k], names);
                    assert(made[k] =~= only(row_event(all[k]), Include::Only(names)));
                }
            }
        }
    }
}

} // verus!

#[verus_verify]
impl Lowerer<'_> {
    /// `readFile()` as its nodes, or with a `limit` asked of the vendor. Where the call is
    /// not of a form that is lowered here, the flow and the plans are as they were.
    #[verus_spec(r =>
        requires
            crate::cql::steps::pending_holds(),
            old(flow).told(old(self).query@, old(self).plans()),
            staged(*old(flow)),
        ensures
            final(self).query == old(self).query,
            final(self).depth == old(self).depth,
            has_all(final(self).plans(), old(self).plans()),
            !r ==> *final(flow) == *old(flow) && final(self).plans() == old(self).plans(),
            r ==> final(flow).told(final(self).query@, final(self).plans())
                && staged(*final(flow))
                && exists|s: Stage|
                    (join_means(old(self).query@, old(flow).cols.layout(), *call, old(self).depth as nat, s, final(flow).cols.layout()) || is_box(s))
                        && final(flow).may() == #[trigger] behind(old(flow).may(), s),
    )]
    #[expect(
        clippy::too_many_lines,
        reason = "the proof stands beside the code it proves"
    )]
    pub(super) fn read_file_step(&mut self, call: &Call, flow: &mut Flow, at: ByteSpan) -> bool {
        if call.name.as_str() != "readFile" {
            return false;
        }
        if given(call, "limit").is_some() {
            self.boxed_call(call, flow, at);
            return true;
        }
        let parameters = ["file", "include"];
        if call.stray || !each_once(call, &parameters) || !is_source(&flow.plan) {
            return false;
        }
        let (Some(file), Some(_)) = (given(call, "file"), given(call, "include")) else {
            return false;
        };
        let Some(files) = self.lookup_files(file) else {
            return false;
        };
        let Some(written) = names_written(call, "include") else {
            return false;
        };
        proof_decl! {
            let ghost include = texts_of(written@);
            let ghost asked = written@;
        }
        let names = each_name_once(written);
        if names.is_empty() || !no_own(&names) {
            return false;
        }
        proof_decl! {
            let ghost plans = self.plans();
            let ghost query = self.query@;
            let ghost (was, start) = (flow.may(), *flow);
            let ghost old_j = start.plan.formal();
            let ghost of = texts_of(files@);
        }
        let mut parts: Vec<Plan> = Vec::new();
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= files@.len(),
                of == texts_of(files@),
                parts@.len() == i,
                forall|k: int| 0 <= k < i ==> reads(#[trigger] parts@[k].formal(), of[k]),
            decreases files@.len() - i,
        ))]
        while i < files.len() {
            let part = Plan::reference(files[i].as_str(), names.clone());
            proof_decl! { let ghost made = part.formal(); }
            let part = placed::plan(&self.s, part, at);
            proof! {
                assert forall|p: means::Plan| #[trigger] says_plan(part.formal(), p) implies (
                p matches means::Plan::Reference { name, .. } && name == of[i as int]) by {
                    assert(says_plan(made, p));
                    lemma_reference(made, files@[i as int]@, each(names@), p);
                }
            }
            parts.push(part);
            i += 1;
        }
        let first = if parts.len() == 1 {
            let only_one = parts.remove(0);
            proof! {
                assert(of =~= seq![of[0]]);
                lemma_one_gathers(only_one.formal(), of[0]);
            }
            only_one
        } else {
            proof_decl! { let ghost listed = parts@; }
            let all = Plan::union(parts);
            proof! {
                let json = listed.map_values(|p: Plan| p.formal());
                assert(each(listed) =~= formal::Json::List(json));
                assert forall|k: int| 0 <= k < json.len() implies reads(#[trigger] json[k], of[k]) by {
                    assert(json[k] == listed[k].formal());
                }
                lemma_all_gather(all.formal(), json, of);
            }
            let placed = placed::plan(&self.s, all, at);
            proof! {
                assert(gathers(placed.formal(), of));
            }
            placed
        };
        proof_decl! {
            let ghost inner = first.formal();
            let ghost columns = names@;
        }
        let node = first.project(Vec::new(), names.clone());
        proof_decl! { let ghost b_map = node.formal(); }
        flow.plan = placed::plan(&self.s, node, at);
        let mut cols = grouped_columns();
        cols.made = Names::new();
        cols.made.extend(names.as_slice());
        cols.lost = true;
        flow.cols = cols;
        proof! {
            let texts = texts_of(names@);
            let stage = files_stage(of, include);
            assert forall|p: means::Plan| #[trigger] says_plan(flow.plan.formal(), p) implies says_map(
                p,
                inner,
                Seq::empty(),
                Some(texts),
                Seq::empty(),
            ) by {
                assert(says_plan(b_map, p));
                lemma_projects(b_map, inner, Seq::empty(), columns, p);
            }
            lemma_names_kept(asked, names@);
            let after = flow.cols.layout();
            assert(after.elements == Map::<Text, Text>::empty());
            lemma_columns_kept(texts);
            assert(flow.cols.made.of() =~= texts.to_set());
            assert(after.made =~= texts.to_set());
            let t = flow.shape(query);
            assert(flow.cols.kept().1 =~= Seq::empty());
            assert(t.by =~= super::super::super::flow::sort_nodes::any_order());
            lemma_plans_files(*self);
            lemma_read_flows(flow.plan.formal(), inner, old_j, plans, start.shape(query), t, was, of, texts, include);
            flow.said@ = behind(was, stage);
            lemma_behind_closed(was, stage);
            assert(self.plans() == plans);
            assert(flow.told(self.query@, self.plans()));
            assert(staged(*flow));
            assert(parameters@.map_values(|one: &str| one@) =~= seq!["file"@, "include"@]);
            lemma_says_read(query, start.cols.layout(), *call, self.depth as nat, after, *file, of, include);
            assert(flow.may() == behind(was, stage));
        }
        true
    }

    /// The lookup files that `file` writes out, none of them a table of the query's.
    #[verus_spec(r =>
        ensures
            r matches Some(files) ==> ({
                let items = items_of(*file);
                &&& items.len() > 0
                &&& files@.len() == items.len()
                &&& forall|i: int| 0 <= i < items.len() ==> {
                    &&& spelled(#[trigger] items[i]) == Some(files@[i]@)
                    &&& files@[i]@.len() > 0
                    &&& defined_table(self.query@, files@[i]@) is None
                }
            }),
    )]
    fn lookup_files(&self, file: &Arg) -> Option<Vec<String>> {
        let items: &[Arg] = match items_in(file) {
            Some(items) => items.as_slice(),
            None => core::slice::from_ref(file),
        };
        proof! { assert(items@ =~= items_of(*file)); }
        if items.is_empty() {
            return None;
        }
        let mut files: Vec<String> = Vec::new();
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                items@ == items_of(*file),
                i <= items@.len(),
                files@.len() == i,
                forall|k: int| 0 <= k < i ==> {
                    &&& spelled(#[trigger] items@[k]) == Some(files@[k]@)
                    &&& files@[k]@.len() > 0
                    &&& defined_table(self.query@, files@[k]@) is None
                },
            decreases items@.len() - i,
        ))]
        while i < items.len() {
            let name = text_written(&items[i])?;
            if name.as_str().unicode_len() == 0
                || self.tables.contains_key(name)
                || self.defines_table(name.as_str())
            {
                return None;
            }
            files.push(name.clone());
            i += 1;
        }
        Some(files)
    }
}

verus! {

/// A parameter that no argument is of has no items.
proof fn lemma_not_given(args: Seq<(Text, Arg)>, parameter: Text)
    requires
        forall|i: int| 0 <= i < args.len() ==> (#[trigger] args[i]).0 != parameter,
    ensures
        items_given(args, parameter) == Seq::<Arg>::empty(),
    decreases args.len(),
{
    if args.len() > 0 {
        assert(args.last() == args[args.len() - 1]);
        assert forall|i: int| 0 <= i < args.drop_last().len() implies (
        #[trigger] args.drop_last()[i]).0 != parameter by {
            assert(args.drop_last()[i] == args[i]);
        }
        lemma_not_given(args.drop_last(), parameter);
    }
}

/// A call of these files and this `include`, with no `limit`, is `readFile()` of them.
proof fn lemma_says_read(
    query: Text,
    before: Layout,
    call: Call,
    depth: nat,
    after: Layout,
    file: Arg,
    files: Seq<Text>,
    include: Seq<Text>,
)
    requires
        call.name@ == "readFile"@,
        !call.stray,
        once_each(args_of(call)),
        of_parameters(args_of(call), seq!["file"@, "include"@]),
        argument(args_of(call), "file"@) == Some(file),
        argument(args_of(call), "include"@) is Some,
        argument(args_of(call), "limit"@) is None,
        names_given(args_of(call), "include"@) == Some(include),
        items_of(file).len() > 0,
        files.len() == items_of(file).len(),
        forall|i: int|
            0 <= i < files.len() ==> {
                &&& spelled(#[trigger] items_of(file)[i]) == Some(files[i])
                &&& files[i].len() > 0
                &&& defined_table(query, files[i]) is None
            },
    ensures
        join_means(query, before, call, depth, files_stage(files, include), after),
{
    reveal_strlit("readFile");
    reveal_strlit("join");
    reveal_strlit("selfJoin");
    reveal_strlit("selfJoinFilter");
    reveal_strlit("match");
    reveal_strlit("matchAsArray");
    reveal_strlit("defineTable");
    reveal_strlit("file");
    reveal_strlit("table");
    reveal_strlit("include");
    let args = args_of(call);
    assert("readFile"@.len() == 8 && "join"@.len() == 4 && "selfJoin"@.len() == 8);
    assert("selfJoin"@[0] != "readFile"@[0]);
    assert("selfJoinFilter"@.len() == 14 && "match"@.len() == 5 && "matchAsArray"@.len() == 12);
    assert("defineTable"@.len() == 11);
    assert("table"@.len() == 5 && "file"@.len() == 4 && "include"@.len() == 7);
    assert forall|i: int| 0 <= i < args.len() implies (#[trigger] args[i]).0 != "table"@ by {
        assert(seq!["file"@, "include"@].contains(args[i].0));
    }
    lemma_not_given(args, "table"@);
    lemma_items_once(args, "file"@, file);
    let named = items_given(args, "file"@) + items_given(args, "table"@);
    assert(named =~= items_of(file));
    assert(once_but(args, seq!["file"@, "table"@]));
    let parameters = seq!["file"@, "table"@, "include"@, "limit"@];
    assert forall|i: int| 0 <= i < args.len() implies parameters.contains(
        (#[trigger] args[i]).0,
    ) by {
        assert(seq!["file"@, "include"@].contains(args[i].0));
        assert(parameters[0] == "file"@ && parameters[2] == "include"@);
    }
    let tables = files.map_values(|f: Text| file_rows(f));
    assert(tables.len() == named.len());
    assert forall|i: int| 0 <= i < named.len() implies named_text(#[trigger] named[i]) by {
        assert(spelled(items_of(file)[i]) == Some(files[i]));
    }
    assert forall|i: int| 0 <= i < named.len() implies named_rows(
        query,
        spelled(named[i])->0,
        depth,
        #[trigger] tables[i],
    ) by {
        assert(spelled(items_of(file)[i]) == Some(files[i]));
    }
    assert(files_stage(files, include) == in_any_order(
        read_stage(tables, Include::Only(include), None),
    ));
    assert(read_file_says(query, call, depth, files_stage(files, include)));
}

/// Two lists that have the same names have the same set of texts.
proof fn lemma_names_kept(all: Seq<String>, once: Seq<String>)
    requires
        forall|c: Text| #[trigger] has_name(once, c) == has_name(all, c),
    ensures
        forall|c: Text| texts_of(all).contains(c) <==> texts_of(once).contains(c),
        texts_of(all).to_set() == texts_of(once).to_set(),
{
    assert forall|c: Text| texts_of(all).contains(c) <==> texts_of(once).contains(c) by {
        lemma_named(all, c);
        lemma_named(once, c);
        assert(has_name(once, c) == has_name(all, c));
    }
    assert(texts_of(all).to_set() =~= texts_of(once).to_set());
}

proof fn lemma_named(of: Seq<String>, c: Text)
    ensures
        has_name(of, c) == texts_of(of).contains(c),
{
    if has_name(of, c) {
        let k = choose|k: int| 0 <= k < of.len() && (#[trigger] of[k])@ == c;
        assert(texts_of(of)[k] == c);
    }
    if texts_of(of).contains(c) {
        let k = texts_of(of).index_of(c);
        assert(of[k]@ == c);
    }
}

/// A name that does not begin with `$` is its own column.
proof fn lemma_columns_kept(names: Seq<Text>)
    requires
        forall|i: int|
            0 <= i < names.len() ==> (#[trigger] names[i]).len() > 0 && names[i][0] != '$',
    ensures
        names.to_set().map(|name: Text| column_of(name)) == names.to_set(),
{
    let set = names.to_set();
    assert forall|c: Text| #[trigger] set.contains(c) implies column_of(c) == c by {
        let i = names.index_of(c);
        assert(names[i] == c);
    }
    assert forall|c: Text| set.map(|name: Text| column_of(name)).contains(c) <==> set.contains(
        c,
    ) by {
        if set.contains(c) {
            assert(column_of(c) == c);
        }
    }
    assert(set.map(|name: Text| column_of(name)) =~= set);
}

} // verus!

/// Whether none of some names is empty or begins with `$`.
#[verus_spec(r =>
    ensures
        r ==> forall|i: int|
            0 <= i < names@.len() ==> (#[trigger] names@[i])@.len() > 0 && names@[i]@[0] != '$',
)]
fn no_own(names: &[String]) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= names@.len(),
            forall|k: int|
                0 <= k < i ==> (#[trigger] names@[k])@.len() > 0 && names@[k]@[0] != '$',
        decreases names@.len() - i,
    ))]
    while i < names.len() {
        let name = names[i].as_str();
        if name.unicode_len() == 0 || name.get_char(0) == '$' {
            return false;
        }
        i += 1;
    }
    true
}
