//! The rows of an input of which nothing is unnested: each event of its source as it
//! was, with the value of each path that the query reads in the path's own column.
//!
//! Ghost only: `fields::Input::plan` makes the node.

use opentide_semantics::env::{Scope, Stop, Table};
use opentide_semantics::json as formal;
use opentide_semantics::kept_columns::lemma_over;
use opentide_semantics::meaning::{World, table};
use opentide_semantics::module as means;
use opentide_semantics::nodes::{names_it, staying};
use opentide_semantics::value::{Record, Text, Value, column, holds, one, place, value_at};
use opentide_yaral::reading::{Path, Step as Raw};
use vstd::prelude::*;

use super::beside::{gives_some, lemma_value_in, value_in};
use super::fields::Input;
use super::fits::{
    comes_from, input_of, lemma_value_under, located, own_root, path_fits, path_value, plain,
    source_root,
};
use super::meaning::asked::{Asked, Root, Seen, Step, Typing};
use super::meaning::fields::{
    or_zero, root_of, rootless, seen, start, step_of, steps_of, typed_after, zero,
};
use super::own::{
    event_value, last_repeated, lemma_first_steps, lemma_list_told, lemma_value_told,
    lemma_walked_repeats, repeated_at, set_right, told_of,
};
use super::spelled::unique::{lemma_spelled_unique, spelled};
use super::spelled::{below_root, ends_repeated, read_name, walked};
use super::{Ctx, Lowering};
use crate::form::{Term, Value as Part};
use crate::made::nodes::{is_node, lemma_map_says};
use crate::made::{dressed, each_pair, lemma_dressed_plan, says_plan, says_term};
use crate::told::plans::lemma_node;
use crate::told::rows::{lemma_map_on, set_on, within};
use crate::told::{gives, lemma_plain_gives, worth};

verus! {

/// Whether a plan is another with some columns set in each row, or the other itself
/// where there are none.
pub(super) open spec fn sets_over(
    j: formal::Json,
    from: formal::Json,
    set: Seq<(String, Term)>,
) -> bool {
    if set.len() == 0 {
        j == from
    } else {
        exists|m: formal::Json| #[trigger]
            dressed(j, m) && is_node(m, "map"@, seq![("input"@, from), ("set"@, each_pair(set))])
    }
}

/// Whether a row has the value of each path of an event that a column is set for, in that
/// column, and what the event had in every other.
pub(super) open spec fn holds_paths(
    q: Asked,
    root: Root,
    of: Seen,
    set: Seq<(String, Term)>,
    row: Record,
) -> bool {
    &&& forall|under: Seq<Step>, all: bool, k: int|
        #![trigger event_value(q, of, root, under, all), set[k]]
        0 <= k < set.len() && set[k].0@ == spelled(under) && told_of(of, root, under, all) ==> one(
            column(Value::Map(row), spelled(under)),
        ) == event_value(q, of, root, under, all)
    &&& forall|name: Text|
        (forall|k: int| 0 <= k < set.len() ==> (#[trigger] set[k]).0@ != name) ==> #[trigger] holds(
            row,
            name,
        ) == holds(of.event, name) && value_at(row, name) == value_at(of.event, name)
}

/// What a record has under a name that it has.
pub(super) proof fn lemma_found(r: Record, name: Text)
    ensures
        -1 <= place(r, name) < r.len(),
        place(r, name) >= 0 ==> r[place(r, name)].0 == name,
        forall|i: int| 0 <= i < r.len() && (#[trigger] r[i]).0 == name ==> place(r, name) >= 0,
    decreases r.len(),
{
    if r.len() > 0 {
        lemma_found(r.drop_last(), name);
        assert forall|i: int| 0 <= i < r.len() && (#[trigger] r[i]).0 == name implies place(r, name)
            >= 0 by {
            if i < r.len() - 1 {
                assert(r.drop_last()[i] == r[i]);
            }
        }
    }
}

/// What a column is read as is read as itself.
pub(super) proof fn lemma_one_once(v: Value)
    ensures
        one(one(v)) == one(v),
    decreases v,
{
    if let Value::List(items) = v {
        if items.len() == 1 {
            lemma_one_once(items[0]);
        }
    }
}

/// The value of a path that is proved is read from a column as it is: it is no list of one.
proof fn lemma_value_whole(q: Asked, of: Seen, root: Root, under: Seq<Step>, all: bool)
    requires
        told_of(of, root, under, all),
        one(zero(q, Typing::Unknown)) == zero(q, Typing::Unknown),
    ensures
        one(event_value(q, of, root, under, all)) == event_value(q, of, root, under, all),
{
    let v = column(Value::Map(of.event), spelled(under));
    lemma_one_once(v);
    if last_repeated(start(root), under) {
        lemma_list_told(q, of, root, under, all);
    } else {
        lemma_value_told(q, of, root, under, all);
        let typing = typed_after(start(root), under);
        assert(one(or_zero(q, typing, one(v))) == or_zero(q, typing, one(v)));
    }
}

/// A path of an input is one that its row fits, where the row has the value of the path in
/// the path's column.
pub(super) proof fn lemma_own_fits(
    l: Lowering,
    q: Asked,
    w: World,
    at: Scope,
    i: int,
    path: Path,
    all: bool,
)
    requires
        0 <= i < l.inputs@.len() && i <= usize::MAX,
        plain(l, path),
        located(l, path) matches Some((n, _)) && n == i,
        !(l.inputs@[i].source is Stage),
        comes_from(l.inputs@[i].source, seen(q, path.of@).from),
        ({
            let (of, root) = (seen(q, path.of@), own_root(l.inputs@[i].source));
            let under = rootless(steps_of(path));
            told_of(of, root, under, all) && one(column(Value::Map(at.row), spelled(under)))
                == event_value(q, of, root, under, all)
        }),
    ensures
        path_fits(l, Ctx::Below(i as usize), q, w, at, path, all),
{
    let source = l.inputs@[i].source;
    let steps = steps_of(path);
    let (of, root) = (seen(q, path.of@), own_root(source));
    let under = rootless(steps);
    let raw = below_root(path.steps@);
    assert(input_of(l, path.of@) == Some(i));
    assert(path.steps@.map_values(|step: Raw| step_of(step)) =~= steps);
    assert(source_root(source, path.steps@) == root);
    assert(root_of(of.from, steps) == root);
    assert(raw.map_values(|step: Raw| step_of(step)) =~= under);
    let typed = walked(root, raw).steps;
    assert(located(l, path) == Some((i, typed)));
    let n = raw.len() as int;
    lemma_first_steps(root, raw, n);
    assert(typed.take(n) =~= typed);
    assert(under.take(n) =~= under);
    lemma_walked_repeats(root, raw, n - 1);
    assert(typed.last() == typed[n - 1]);
    assert(ends_repeated(typed) == last_repeated(start(root), under));
    if last_repeated(start(root), under) {
        assert(repeated_at(start(root), under, under.len() - 1));
    }
    assert(read_name(typed, all) == spelled(under));
    lemma_value_under(q, path);
    assert(path_value(q, path, all, typed) == event_value(q, of, root, under, all));
    lemma_plain_gives(
        w,
        means::Term::Field(spelled(under), None),
        at,
        event_value(q, of, root, under, all),
    );
}

/// Whether some values are those of some columns: each has a value of the path of an event
/// whose column it is, where that is proved.
spec fn values_told(
    q: Asked,
    root: Root,
    of: Seen,
    set: Seq<(String, Term)>,
    values: Seq<Value>,
) -> bool {
    &&& values.len() == set.len()
    &&& forall|under: Seq<Step>, all: bool, k: int|
        #![trigger event_value(q, of, root, under, all), set[k]]
        0 <= k < set.len() && set[k].0@ == spelled(under) && told_of(of, root, under, all)
            ==> values[k] == event_value(q, of, root, under, all)
}

/// The values of the columns that are set in a row.
spec fn values_set(w: World, set: Seq<(String, Term)>, at: Scope, row: Record) -> Seq<Value> {
    Seq::new(set.len(), |k: int| value_in(w, set[k].1, Scope { row, ..at }))
}

/// A row with those columns set has the values.
#[verifier::spinoff_prover]
proof fn lemma_row_set(
    q: Asked,
    root: Root,
    of: Seen,
    set: Seq<(String, Term)>,
    named: Seq<(Text, means::Term)>,
    values: Seq<Value>,
)
    requires
        values_told(q, root, of, set, values),
        named.len() == set.len(),
        forall|k: int| 0 <= k < set.len() ==> (#[trigger] named[k]).0 == set[k].0@,
        one(zero(q, Typing::Unknown)) == zero(q, Typing::Unknown),
    ensures
        holds_paths(
            q,
            root,
            of,
            set,
            set_on(
                of.event,
                named,
                None,
                means::Naming { names: Seq::empty(), like: Seq::empty() },
                values,
            ),
        ),
{
    let nothing = means::Naming { names: Seq::empty(), like: Seq::empty() };
    let more = Seq::new(named.len(), |k: int| (named[k].0, values[k]));
    let row = set_on(of.event, named, None, nothing, values);
    lemma_all_stay(of.event);
    assert(row == opentide_semantics::value::over(of.event, more));
    assert forall|under: Seq<Step>, all: bool, k: int|
        #![trigger event_value(q, of, root, under, all), set[k]]
        0 <= k < set.len() && set[k].0@ == spelled(under) && told_of(
            of,
            root,
            under,
            all,
        ) implies one(column(Value::Map(row), spelled(under))) == event_value(
        q,
        of,
        root,
        under,
        all,
    ) by {
        let name = spelled(under);
        lemma_over(of.event, more, name);
        lemma_found(more, name);
        assert(named[k].0 == name);
        assert(more[k].0 == name);
        let p = place(more, name);
        assert(named[p].0 == set[p].0@);
        assert(more[p] == (named[p].0, values[p]));
        assert(set[p].0@ == spelled(under));
        assert(values[p] == event_value(q, of, root, under, all));
        lemma_value_whole(q, of, root, under, all);
        lemma_whole_column(row, name);
    }
    assert forall|name: Text|
        (forall|k: int|
            0 <= k < set.len() ==> (#[trigger] set[k]).0@ != name) implies #[trigger] holds(
        row,
        name,
    ) == holds(of.event, name) && value_at(row, name) == value_at(of.event, name) by {
        lemma_over(of.event, more, name);
        lemma_found(more, name);
        let p = place(more, name);
        if p >= 0 {
            assert(named[p].0 == set[p].0@);
            assert(more[p] == (named[p].0, values[p]));
        }
    }
}

/// A column that a row has under its whole name is read there.
pub(super) proof fn lemma_whole_column(row: Record, name: Text)
    requires
        holds(row, name),
    ensures
        column(Value::Map(row), name) == value_at(row, name),
{
    reveal(column);
}

/// Every column of a row stays where none is named to go.
pub(super) proof fn lemma_all_stay(row: Record)
    ensures
        staying(row, None, means::Naming { names: Seq::empty(), like: Seq::empty() }) == row,
    decreases row.len(),
{
    let drop = means::Naming { names: Seq::empty(), like: Seq::empty() };
    reveal(Seq::filter);
    if row.len() > 0 {
        lemma_all_stay(row.drop_last());
        assert(!names_it(drop, row.last().0));
        assert(row.drop_last().push(row.last()) =~= row);
    }
}

/// What the rows of an input are: one for each of its source, with the same events behind
/// it, that holds the value of each path that is proved in its own column. Of the other
/// columns that are set it is only asked that they have some value.
pub(super) proof fn lemma_own_rows(
    q: Asked,
    w: World,
    root: Root,
    set: Seq<(String, Term)>,
    sees: spec_fn(Record) -> Seen,
    from: formal::Json,
    j: formal::Json,
    p: means::Plan,
    at: Scope,
)
    requires
        q.env == w.env,
        one(zero(q, Typing::Unknown)) == zero(q, Typing::Unknown),
        is_node(j, "map"@, seq![("input"@, from), ("set"@, each_pair(set))]),
        says_plan(j, p),
        forall|k: int, here: Scope, of: Seen, under: Seq<Step>, all: bool|
            #![trigger worth(w, set[k].1, here, event_value(q, of, root, under, all))]
            0 <= k < set.len() && here.row == of.event && set[k].0@ == spelled(under) && told_of(
                of,
                root,
                under,
                all,
            ) ==> worth(w, set[k].1, here, event_value(q, of, root, under, all)),
        forall|k: int, here: Scope|
            #![trigger gives_some(w, set[k].1, here)]
            0 <= k < set.len() ==> gives_some(w, set[k].1, here),
        p matches means::Plan::Map { input, .. } ==> (table(w, *input, at.part(0)) matches Ok(rows)
            ==> forall|i: int|
            0 <= i < rows.len() ==> sees((#[trigger] rows[i]).row).event == rows[i].row),
    ensures
        p matches means::Plan::Map { input, .. } && says_plan(from, *input) && match table(
            w,
            *input,
            at.part(0),
        ) {
            Err(stop) => table(w, p, at) == Err::<Table, Stop>(stop),
            Ok(rows) => table(w, p, at) matches Ok(out) && out.len() == rows.len() && forall|i: int|

                0 <= i < rows.len() ==> (#[trigger] out[i]).behind == rows[i].behind && holds_paths(
                    q,
                    root,
                    sees(rows[i].row),
                    set,
                    out[i].row,
                ),
        },
{
    lemma_set_node(j, from, set, p);
    let named = p->Map_set;
    let values = |row: Record| values_set(w, set, at, row);
    let good = |row: Record| true;
    assert forall|here: Scope, k: int|
        within(here, at) && good(here.row) && 0 <= k < named.len() implies #[trigger] gives(
        w,
        named[k].1,
        here,
        values(here.row)[k],
    ) by {
        let there = Scope { row: here.row, ..at };
        assert(named[k].0 == set[k].0@);
        assert(says_term(set[k].1.formal(), named[k].1));
        assert(gives_some(w, set[k].1, there));
        let v = choose|v: Value| #[trigger] worth(w, set[k].1, there, v);
        lemma_value_in(w, set[k].1, named[k].1, there, here, v);
    }
    lemma_map_on(w, p, at, values, good);
    if let Ok(rows) = table(w, *p->Map_input, at.part(0)) {
        assert forall|i: int| 0 <= i < rows.len() implies (#[trigger] table(
            w,
            p,
            at,
        )->Ok_0[i]).behind == rows[i].behind && holds_paths(
            q,
            root,
            sees(rows[i].row),
            set,
            table(w, p, at)->Ok_0[i].row,
        ) by {
            let row = rows[i].row;
            let of = sees(row);
            let there = Scope { row, ..at };
            assert forall|under: Seq<Step>, all: bool, k: int|
                #![trigger event_value(q, of, root, under, all), set[k]]
                0 <= k < set.len() && set[k].0@ == spelled(under) && told_of(
                    of,
                    root,
                    under,
                    all,
                ) implies values(row)[k] == event_value(q, of, root, under, all) by {
                assert(named[k].0 == set[k].0@);
                assert(says_term(set[k].1.formal(), named[k].1));
                let v = event_value(q, of, root, under, all);
                assert(worth(w, set[k].1, there, v));
                lemma_value_in(w, set[k].1, named[k].1, there, there, v);
            }
            lemma_row_set(q, root, of, set, named, values(row));
        }
    }
}

/// The rows of an input of which nothing is unnested, whose plan is `j` over that of its
/// source (`Input::plan`): each is a row of the source, with the value of each path that
/// the input has a column for and that is proved of the row (`own::told_of`), in that column.
/// A column of another path only has to have some value, which each of a laid out input has
/// (`laid::lemma_laid_gives`), so that one such path, or one event that lacks what the proof
/// of a path asks, leaves the others.
pub(super) proof fn lemma_input_rows(
    q: Asked,
    w: World,
    input: Input,
    sees: spec_fn(Record) -> Seen,
    from: formal::Json,
    j: formal::Json,
    p: means::Plan,
    at: Scope,
)
    requires
        q.env == w.env,
        one(zero(q, Typing::Unknown)) == zero(q, Typing::Unknown),
        input.unnests_nothing(),
        input.right(),
        input.depths@[0].0@.len() > 0,
        sets_over(j, from, input.depths@[0].0@),
        says_plan(j, p),
        p matches means::Plan::Map { input: source, .. } ==> (table(
            w,
            *source,
            at.part(0),
        ) matches Ok(rows) ==> forall|i: int|
            0 <= i < rows.len() ==> sees((#[trigger] rows[i]).row).event == rows[i].row),
        forall|k: int, here: Scope|
            #![trigger gives_some(w, input.depths@[0].0@[k].1, here)]
            0 <= k < input.depths@[0].0@.len() ==> gives_some(w, input.depths@[0].0@[k].1, here),
    ensures
        p matches means::Plan::Map { input: source, .. } && says_plan(from, *source) && match table(
            w,
            *source,
            at.part(0),
        ) {
            Err(stop) => table(w, p, at) == Err::<Table, Stop>(stop),
            Ok(rows) => table(w, p, at) matches Ok(out) && out.len() == rows.len() && forall|i: int|

                0 <= i < rows.len() ==> (#[trigger] out[i]).behind == rows[i].behind && holds_paths(
                    q,
                    own_root(input.source),
                    sees(rows[i].row),
                    input.depths@[0].0@,
                    out[i].row,
                ),
        },
{
    let set = input.depths@[0].0@;
    let root = own_root(input.source);
    let m = choose|m: formal::Json| #[trigger]
        dressed(j, m) && is_node(m, "map"@, seq![("input"@, from), ("set"@, each_pair(set))]);
    lemma_dressed_plan(j, m, p);
    assert forall|k: int, here: Scope, of: Seen, under: Seq<Step>, all: bool|
        #![trigger worth(w, set[k].1, here, event_value(q, of, root, under, all))]
        0 <= k < set.len() && here.row == of.event && set[k].0@ == spelled(under) && told_of(
            of,
            root,
            under,
            all,
        ) implies worth(w, set[k].1, here, event_value(q, of, root, under, all)) by {
        assert(set_right(input.source, set[k].0@, set[k].1));
    }
    lemma_own_rows(q, w, root, set, sees, from, m, p, at);
}

/// What a `map` that sets columns alone is read as.
pub(super) proof fn lemma_set_node(
    j: formal::Json,
    from: formal::Json,
    set: Seq<(String, Term)>,
    p: means::Plan,
)
    requires
        is_node(j, "map"@, seq![("input"@, from), ("set"@, each_pair(set))]),
        says_plan(j, p),
    ensures
        p matches means::Plan::Map { input, set: named, keep, drop } && says_plan(from, *input)
            && keep is None && drop == (means::Naming { names: Seq::empty(), like: Seq::empty() })
            && named.len() == set.len() && forall|k: int|
            0 <= k < set.len() ==> (#[trigger] named[k]).0 == set[k].0@ && says_term(
                set[k].1.formal(),
                named[k].1,
            ),
{
    reveal_strlit("node");
    reveal_strlit("input");
    reveal_strlit("set");
    reveal_strlit("keep");
    reveal_strlit("keep_like");
    reveal_strlit("drop");
    reveal_strlit("drop_like");
    let members = seq![("input"@, from), ("set"@, each_pair(set))];
    lemma_node(j, "map"@, members);
    assert(members[0].0 == "input"@ && members[1].0 == "set"@);
    lemma_map_says(j, p);
    let named = p->Map_set;
    assert(each_pair(set)->List_0.len() == set.len());
    assert forall|k: int| 0 <= k < set.len() implies (#[trigger] named[k]).0 == set[k].0@
        && says_term(set[k].1.formal(), named[k].1) by {
        assert(each_pair(set)->List_0[k] == crate::made::pair(set[k]));
    }
    assert(p->Map_drop.names =~= Seq::empty() && p->Map_drop.like =~= Seq::empty());
}

} // verus!
