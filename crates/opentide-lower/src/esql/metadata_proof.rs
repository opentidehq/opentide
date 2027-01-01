//! The metadata that a `FROM` asks for and no event has: `_version`, `_score`, `_ignored`.
//!
//! The lowering asks the engine for each, of the row of each event, and sets a column with
//! what it answers. [`stages::read_row`](super::stages::read_row) says the same with one
//! question for all of them, by the name and the event's id. That the two questions have one
//! answer is the premise on the engine ([`answers_metadata`]).
//!
//! Only ghost code: a normal build has none of it.
use opentide_esql::reading::Source;
use opentide_semantics::env::{Ask, Reply, Scope, Stop, Table, Tuple, each};
use opentide_semantics::json::Json;
use opentide_semantics::kept_columns::lemma_with;
use opentide_semantics::meaning::{World, arguments, reply, table, term, visible};
use opentide_semantics::module as means;
use opentide_semantics::nodes::event_row;
use opentide_semantics::spelled::{lemma_arguments, lemma_box, nth_argument};
use opentide_semantics::value::{Record, Text, Value, one, over, value_at};
use vstd::prelude::*;

use super::columns_proof::{flat, flat_row, lemma_doubled_one};
use super::evaluated_proof::lemma_map_names;
use super::renamed_proof::lemma_put_at;
use super::sources_proof::{metadata_of, plain_metadata};
use super::staged::{How, is_read};
use super::stages::{Told, ask, metadata_columns, read_row};
use super::value::doubled;
use crate::form::{Term, Value as _};
use crate::made::nodes::is_node;
use crate::made::{each_pair, pair, says_plan, says_term};
use crate::told::gives;

verus! {

// What is asked -------------------------------------------------------------------------
/// The metadata that no event has.
pub(super) open spec fn others(names: Seq<Text>) -> Seq<Text> {
    names.filter(|n: Text| !plain_metadata(n))
}

/// A piece of metadata of the event of a row, as [`read_row`] says it.
pub(super) open spec fn piece(t: Told, name: Text, row: Record) -> Value {
    ask(t, "ESQL_METADATA"@, seq![Value::Str(name), value_at(row, "$id"@)])
}

/// **The premise on the engine.** Asked for a piece of metadata, by its name and with the row
/// of an event, it answers with that of the event. A piece is no map and no list of lists, and
/// but for `_ignored` it is one value. Elasticsearch 9.5.6 gives `_version`, `_score` and
/// `_index_mode` so, and `_ignored` as a list; its `_source` is a map, so of a `FROM` that
/// asks for it this says nothing.
///
/// A module's row has not the event's id in what a box is given. So where two events have the
/// same fields, this asks that they have the same metadata.
pub(super) open spec fn answers_metadata(t: Told, of: Source) -> bool {
    let names = metadata_of(of.metadata@);
    &&& forall|n: Text, i: int, q: Ask|
        #![trigger names.contains(n), t.events[i], (t.env.boxes)(q)]
        names.contains(n) && !plain_metadata(n) && 0 <= i < t.events.len() && q.call.name == n
            && q.args == seq![Value::Map(visible(event_row(t.events[i])))] ==> (t.env.boxes)(q)
            == Reply::Gives(piece(t, n, event_row(t.events[i])))
    &&& forall|n: Text, i: int|
        #![trigger names.contains(n), t.events[i]]
        names.contains(n) && !plain_metadata(n) && 0 <= i < t.events.len() ==> {
            let v = piece(t, n, event_row(t.events[i]));
            flat(v) && (n != "_ignored"@ ==> !(one(v) is List))
        }
}

/// The columns that the lowering sets beside an event's.
pub(super) open spec fn set_of(t: Told, names: Seq<Text>, row: Record) -> Record {
    let all = others(names);
    Seq::new(all.len(), |k: int| (doubled(all[k]), piece(t, all[k], row)))
}

/// The row of an event with its metadata, as the plan has it.
pub(super) open spec fn with_metadata(t: Told, names: Seq<Text>, row: Record) -> Record {
    over(row, set_of(t, names, row))
}

/// The same of each of some rows.
pub(super) open spec fn all_with_metadata(t: Told, names: Seq<Text>, rows: Table) -> Table {
    Seq::new(
        rows.len(),
        |k: int| Tuple { row: with_metadata(t, names, rows[k].row), behind: rows[k].behind },
    )
}

/// Whether these are the columns that the lowering writes.
pub(super) open spec fn writes_metadata(set: Seq<(String, Term)>, names: Seq<Text>) -> bool {
    let all = others(names);
    &&& set.len() == all.len()
    &&& forall|k: int|
        0 <= k < set.len() ==> (#[trigger] set[k]).0@ == doubled(all[k]) && asks_row(
            set[k].1,
            all[k],
        )
}

/// Whether a term asks the engine by this name, with the row.
pub(super) open spec fn asks_row(of: Term, name: Text) -> bool {
    forall|x: means::Term| #[trigger]
        says_term(of.formal(), x) ==> (x matches means::Term::Opaque(call) && call.name == name
            && call.args.len() == 1 && call.args[0] is Row)
}

// The columns -----------------------------------------------------------------------------
/// One name more.
pub(super) proof fn lemma_others_push(names: Seq<Text>, n: Text)
    ensures
        others(names.push(n)) == if plain_metadata(n) {
            others(names)
        } else {
            others(names).push(n)
        },
{
    reveal(Seq::filter);
    assert(names.push(n).drop_last() =~= names);
}

/// Which they are.
pub(super) proof fn lemma_others(names: Seq<Text>)
    ensures
        forall|n: Text| #[trigger]
            others(names).contains(n) <==> names.contains(n) && !plain_metadata(n),
    decreases names.len(),
{
    if names.len() > 0 {
        let (rest, last) = (names.drop_last(), names.last());
        lemma_others(rest);
        lemma_others_push(rest, last);
        assert(rest.push(last) =~= names);
        let (had, all) = (others(rest), others(names));
        assert forall|n: Text| #[trigger]
            all.contains(n) <==> names.contains(n) && !plain_metadata(n) by {
            if names.contains(n) && !plain_metadata(n) {
                if n == last {
                    assert(all[had.len() as int] == n);
                } else {
                    let j = names.index_of(n);
                    assert(rest[j] == n);
                    assert(had.contains(n));
                    let k = had.index_of(n);
                    assert(all[k] == n);
                }
            }
            if all.contains(n) {
                let k = all.index_of(n);
                if k < had.len() {
                    assert(had[k] == n);
                    assert(had.contains(n));
                    let j = rest.index_of(n);
                    assert(names[j] == n);
                } else {
                    assert(names[names.len() - 1] == n);
                }
            }
        }
    } else {
        reveal(Seq::filter);
    }
}

/// The columns of one name more.
pub(super) proof fn lemma_metadata_push(names: Seq<Text>, n: Text)
    ensures
        metadata_columns(names.push(n)) == metadata_columns(names).insert(
            n,
            metadata_columns(seq![n])[n],
        ),
{
    let (had, all) = (metadata_columns(names), metadata_columns(names.push(n)));
    assert(seq![n][0] == n);
    assert(seq![n].to_set().contains(n));
    assert forall|m: Text| #[trigger] all.contains_key(m) <==> names.contains(m) || m == n by {
        if names.contains(m) {
            assert(names.push(n)[names.index_of(m)] == m);
        }
        assert(names.push(n)[names.len() as int] == n);
        if names.push(n).contains(m) && m != n {
            assert(names[names.push(n).index_of(m)] == m);
        }
    }
    assert(all =~= had.insert(n, metadata_columns(seq![n])[n]));
}

// The rows --------------------------------------------------------------------------------
/// What `stages` has in the row of an event, under each name.
proof fn lemma_read_at(t: Told, names: Seq<Text>, row: Record, s: Text)
    ensures
        forall|n: Text|
            #![trigger doubled(n)]
            others(names).contains(n) && s == doubled(n) ==> value_at(read_row(t, names, row), s)
                == piece(t, n, row),
        (forall|n: Text| #[trigger] others(names).contains(n) ==> s != doubled(n)) ==> value_at(
            read_row(t, names, row),
            s,
        ) == value_at(row, s),
    decreases names.len(),
{
    lemma_others(names);
    if names.len() > 0 {
        let (rest, last) = (names.drop_last(), names.last());
        lemma_read_at(t, rest, row, s);
        lemma_others(rest);
        assert(names[names.len() - 1] == last);
        assert(names.contains(last));
        if !plain_metadata(last) {
            lemma_put_at(read_row(t, rest, row), doubled(last), piece(t, last, row), s);
        }
        assert forall|n: Text|
            #![trigger doubled(n)]
            others(names).contains(n) && s == doubled(n) implies value_at(
            read_row(t, names, row),
            s,
        ) == piece(t, n, row) by {
            lemma_doubled_one(n, last);
            if n != last {
                let j = names.index_of(n);
                assert(rest[j] == n);
                assert(others(rest).contains(n));
            }
        }
        if forall|n: Text| #[trigger] others(names).contains(n) ==> s != doubled(n) {
            assert forall|n: Text| #[trigger] others(rest).contains(n) implies s != doubled(n) by {
                let j = rest.index_of(n);
                assert(names[j] == n);
                assert(others(names).contains(n));
            }
            if !plain_metadata(last) {
                assert(others(names).contains(last));
            }
        }
    }
}

/// What a row has once columns are written, of which those of one name have one value.
proof fn lemma_over_at(row: Record, set: Record, s: Text, v: Value)
    requires
        forall|k: int| 0 <= k < set.len() && (#[trigger] set[k]).0 == s ==> set[k].1 == v,
    ensures
        value_at(over(row, set), s) == if exists|k: int|
            0 <= k < set.len() && (#[trigger] set[k]).0 == s {
            v
        } else {
            value_at(row, s)
        },
    decreases set.len(),
{
    if set.len() > 0 {
        let (rest, last) = (set.drop_last(), set[set.len() - 1]);
        assert forall|k: int| 0 <= k < rest.len() && (#[trigger] rest[k]).0 == s implies rest[k].1
            == v by {
            assert(set[k] == rest[k]);
        }
        lemma_over_at(row, rest, s, v);
        lemma_with(over(row, rest), last.0, last.1, s);
        if last.0 != s && exists|k: int| 0 <= k < set.len() && (#[trigger] set[k]).0 == s {
            let k = choose|k: int| 0 <= k < set.len() && (#[trigger] set[k]).0 == s;
            assert(rest[k].0 == s);
        }
        if exists|k: int| 0 <= k < rest.len() && (#[trigger] rest[k]).0 == s {
            let k = choose|k: int| 0 <= k < rest.len() && (#[trigger] rest[k]).0 == s;
            assert(set[k].0 == s);
        }
    }
}

/// The row that the plan gives has under each name what `stages` says.
pub(super) proof fn lemma_metadata_at(t: Told, names: Seq<Text>, row: Record, s: Text)
    ensures
        value_at(with_metadata(t, names, row), s) == value_at(read_row(t, names, row), s),
        forall|n: Text|
            #![trigger doubled(n)]
            others(names).contains(n) && s == doubled(n) ==> value_at(
                with_metadata(t, names, row),
                s,
            ) == piece(t, n, row),
        (forall|n: Text| #[trigger] others(names).contains(n) ==> s != doubled(n)) ==> value_at(
            with_metadata(t, names, row),
            s,
        ) == value_at(row, s),
{
    lemma_read_at(t, names, row, s);
    let (all, set) = (others(names), set_of(t, names, row));
    if exists|n: Text| #[trigger] all.contains(n) && s == doubled(n) {
        let n = choose|n: Text| #[trigger] all.contains(n) && s == doubled(n);
        assert forall|k: int| 0 <= k < set.len() && (#[trigger] set[k]).0 == s implies set[k].1
            == piece(t, n, row) by {
            lemma_doubled_one(all[k], n);
        }
        lemma_over_at(row, set, s, piece(t, n, row));
        assert(set[all.index_of(n)].0 == s);
        assert forall|m: Text| #![trigger doubled(m)] s == doubled(m) implies m == n by {
            lemma_doubled_one(m, n);
        }
    } else {
        assert forall|k: int| 0 <= k < set.len() implies (#[trigger] set[k]).0 != s by {
            assert(all.contains(all[k]));
        }
        lemma_over_at(row, set, s, Value::Missing);
    }
}

/// Each of its columns is one of Elasticsearch's.
pub(super) proof fn lemma_metadata_flat(t: Told, of: Source, i: int)
    requires
        answers_metadata(t, of),
        0 <= i < t.events.len(),
        flat_row(event_row(t.events[i])),
    ensures
        flat_row(with_metadata(t, metadata_of(of.metadata@), event_row(t.events[i]))),
{
    let names = metadata_of(of.metadata@);
    let row = event_row(t.events[i]);
    let (all, set) = (others(names), set_of(t, names, row));
    lemma_others(names);
    assert forall|k: int| 0 <= k < set.len() implies flat((#[trigger] set[k]).1) by {
        assert(all.contains(all[k]));
        assert(names.contains(all[k]));
    }
    super::columns_proof::lemma_over_flat(row, set);
}

/// The engine's answer, as a term of a module.
proof fn lemma_asks_row(
    t: Told,
    of: Source,
    i: int,
    n: Text,
    a: Term,
    x: means::Term,
    w: World,
    here: Scope,
)
    requires
        answers_metadata(t, of),
        metadata_of(of.metadata@).contains(n) && !plain_metadata(n),
        0 <= i < t.events.len(),
        here.row == event_row(t.events[i]),
        t.env == w.env,
        asks_row(a, n),
        says_term(a.formal(), x),
    ensures
        gives(w, x, here, piece(t, n, here.row)),
{
    reveal(gives);
    let call = x->Opaque_0;
    let v = piece(t, n, here.row);
    assert forall|other: Scope| #[trigger] crate::told::alike(other, here) implies term(w, x, other)
        == Ok::<Value, Stop>(v) by {
        let args = seq![Value::Map(visible(other.row))];
        let f = nth_argument(w, call.args, other);
        lemma_arguments(w, call.args, other);
        crate::told::lemma_each(1, f);
        assert(f(0) == Ok::<Value, Stop>(args[0]));
        assert(each(1, f)->Ok_0 =~= args);
        assert(arguments(w, call.args, other) == Ok::<Seq<Value>, Stop>(args));
        let q = Ask { call, args, inputs: Seq::empty(), site: other.site };
        assert((t.env.boxes)(q) == Reply::Gives(v));
        lemma_box(w, call, other);
        reveal(term);
        reveal(reply);
    }
}

/// Whether a row is that of an event, as it came.
pub(super) open spec fn of_event(t: Told, row: Record) -> bool {
    exists|i: int| 0 <= i < t.events.len() && row == event_row(#[trigger] t.events[i])
}

/// A `map` of the metadata gives each row of the events with it.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_metadata_rows(
    placed: Json,
    r: Json,
    set: Seq<(String, Term)>,
    p: means::Plan,
    w: World,
    at: Scope,
    h: How,
    of: Source,
    rows: Table,
)
    requires
        says_plan(r, p),
        is_read(h, w),
        answers_metadata(h.t, of),
        writes_metadata(set, metadata_of(of.metadata@)),
        is_node(r, "map"@, seq![("input"@, placed), ("set"@, each_pair(set))]),
        forall|q: means::Plan| #[trigger]
            says_plan(placed, q) ==> table(w, q, at.part(0)) == Ok::<Table, Stop>(rows),
        forall|k: int| 0 <= k < rows.len() ==> of_event(h.t, (#[trigger] rows[k]).row),
    ensures
        table(w, p, at) == Ok::<Table, Stop>(
            all_with_metadata(h.t, metadata_of(of.metadata@), rows),
        ),
{
    let names = metadata_of(of.metadata@);
    let all = others(names);
    lemma_others(names);
    lemma_map_names(placed, each_pair(set), r, p);
    let made = p->Map_set;
    let good = |row: Record| of_event(h.t, row);
    let values = |row: Record| Seq::new(all.len(), |k: int| piece(h.t, all[k], row));
    let listed = each_pair(set)->List_0;
    assert(listed.len() == set.len());
    assert(made.len() == all.len());
    assert forall|k: int| 0 <= k < made.len() implies (#[trigger] made[k]).0 == doubled(all[k])
        && says_term(set[k].1.formal(), made[k].1) by {
        assert(listed[k] == pair(set[k]));
        assert(set[k].0@ == doubled(all[k]));
    }
    assert forall|here: Scope, k: int|
        crate::told::rows::within(here, at) && good(here.row) && 0 <= k
            < made.len() implies #[trigger] gives(w, made[k].1, here, values(here.row)[k]) by {
        let i = choose|i: int|
            0 <= i < h.t.events.len() && here.row == event_row(#[trigger] h.t.events[i]);
        assert(all.contains(all[k]));
        assert(asks_row(set[k].1, all[k]));
        lemma_asks_row(h.t, of, i, all[k], set[k].1, made[k].1, w, here);
    }
    assert(table(w, *p->Map_input, at.part(0)) == Ok::<Table, Stop>(rows));
    crate::told::rows::lemma_map_on(w, p, at, values, good);
    let (keep, drop) = (p->Map_keep, p->Map_drop);
    let to = all_with_metadata(h.t, names, rows);
    let out = table(w, p, at)->Ok_0;
    assert(out.len() == rows.len());
    assert forall|k: int| 0 <= k < rows.len() implies #[trigger] out[k] == to[k] by {
        let x = rows[k];
        assert(out[k].row == crate::told::rows::set_on(x.row, made, keep, drop, values(x.row)));
        super::evaluated_proof::lemma_stays(x.row, keep, drop);
        assert(Seq::new(made.len(), |k: int| (made[k].0, values(x.row)[k])) =~= set_of(
            h.t,
            names,
            x.row,
        ));
    }
    assert(out =~= to);
}

} // verus!
