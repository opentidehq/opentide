//! The stages after a `sort` whose order something of the query reads, such as `prev`,
//! `row_number` or `take`: a run of them.
//!
//! The lowering gives each sorted row its place, a number in a column of its own
//! ([`super::ordered`]), and the stages of the run keep it. So what reads the order reads that
//! number, and rows that tie are in one order for every stage. A stage for which the order says
//! nothing, and the end of the query, take the place away again.
//!
//! The rest of a pipeline is as [`super::staged`] has it. There a `sort` is left out where
//! nothing reads the order; here each stage is what the meaning says of it ([`real_stage`]).
//!
//! Only ghost code: a normal build has none of it.
//!
//! Verus: pending #5243
use opentide_semantics::env::{Fate, Scope, as_map};
use opentide_semantics::json as formal;
use opentide_semantics::meaning::{World, table};
use opentide_semantics::module as means_as;
use opentide_semantics::nodes::staying;
use opentide_semantics::value::{Record, Text, Value, in_order, one, over};
use opentide_semantics::words::{Dir, Place};
use vstd::prelude::*;

use super::Kql;
use super::anew::plan::lemma_filter_alike;
use super::extended::{all_new, covers_extend, walks_extend};
use super::frame::{given_everywhere, goes_on, had_room, reads_alike};
use super::meaning::tables::named::made_names;
use super::meaning::tables::rows::{then, with_rows};
use super::meaning::tables::shapes::shape_step;
use super::meaning::tables::{has_keys, sorted, sorts_of, step, where_rows};
use super::meaning::{Asked, Tabled, found, kept_as};
use super::ordered::{
    are_put, beyond_place, goes_up, has_no_place, is_place, lemma_extend_placed, lemma_put_less,
    lemma_where_placed, place, placed, put, with_places,
};
use super::sorted::order_is_read;
use super::sourced::{knows, lemma_knows_on, lemma_same_extend};
use super::staged::{
    after_stage, after_stages, at_work, bare_rows, carries, covers_stage, covers_stages,
    covers_where, expands, fits_row, gives, gives_so, lemma_at_work_on, lemma_carries_on,
    lemma_eased_at, lemma_gives, lemma_more_named, lemma_one_not_covered, lemma_stage_beside,
    lemma_wider_table, makes_lists, runs, sees, so_far, stands, stood, typed_split, walks_stage,
    walks_stage_by, walks_where, works,
};
use super::topped::numbered::{covers_placed, walks_placed};
use super::topped::{has_no_order, names_order};
use super::tree::{Does, Stage};
use super::types::{Table, Type};
use super::unnamed::{valued, writes};
use super::unnamed_stages::plain_items;
use crate::cql::flow::maps::lemma_drops;
use crate::form::{Plan, Value as _};
use crate::made::nodes::is_node;
use crate::made::{dressed, each, each_pair, says_plan};
use crate::session::{is_named, refers};
use crate::told::applied::{lemma_staying_dropped, lemma_with_map, less};
use crate::told::rows::{lemma_map_on, set_on};

pub(in crate::kql) mod first;
pub(in crate::kql) mod whole;

verus! {

/// The columns that rows are sorted by.
pub(in crate::kql) type By = Vec<(String, Dir, Place)>;

// ------------------------------------------------------------------ which stages
/// Whether a stage begins a run: a `sort` by keys.
pub(in crate::kql) open spec fn starts(s: Stage) -> bool {
    s.is matches Does::Sort(by) && has_keys(by@)
}

/// Whether a stage of a run keeps each row's place.
pub(in crate::kql) open spec fn goes_within(s: Stage) -> bool {
    match s.is {
        Does::Where(e) => e is Some,
        Does::Extend(items) => all_new(items@),
        Does::Serialize => true,
        Does::Take(word, _) => word@ != "sample"@,
        _ => false,
    }
}

/// Whether the order of the rows says nothing of what a stage makes of them.
pub(in crate::kql) open spec fn forgets_order(s: Stage) -> bool {
    s.is is Sort || s.is is Count || s.is is Top || s.is is Distinct
}

/// Whether rows have their places after a stage, by whether they had them before it.
pub(in crate::kql) open spec fn then_placed(ordered: bool, before: bool, s: Stage) -> bool {
    ordered && starts(s) || before && goes_within(s)
}

/// Whether they have them after the first `n` stages.
pub(in crate::kql) open spec fn in_run(ordered: bool, of: Seq<Stage>, n: nat) -> bool
    decreases n,
{
    if 0 < n <= of.len() {
        then_placed(ordered, in_run(ordered, of, (n - 1) as nat), of[n - 1])
    } else {
        false
    }
}

// ------------------------------------------------------------------ what the meaning says
/// What a stage makes of a table, with the columns of its shape. Of every stage but a `sort`
/// that is [`super::staged::after_stage`].
pub(in crate::kql) open spec fn real_stage(q: Asked, t: Tabled, of: Stage) -> Tabled {
    let shape = shape_step(q, t, of);
    Tabled { columns: shape.columns, open: shape.open, stored: shape.stored, ..step(q, t, of) }
}

/// What the first `n` of some stages make of a table.
pub(in crate::kql) open spec fn real_stages(q: Asked, t: Tabled, of: Seq<Stage>, n: nat) -> Tabled
    decreases n,
{
    if 0 < n <= of.len() {
        real_stage(q, real_stages(q, t, of, (n - 1) as nat), of[n - 1])
    } else {
        t
    }
}

// ------------------------------------------------------------------ what is covered
/// Whether a table has nothing by the name of the column that holds the places.
pub(in crate::kql) open spec fn is_apart(t: Tabled) -> bool {
    &&& has_no_place(t.may)
    &&& found(t.columns, place()) is None
}

/// Whether the proof covers a stage of a run that keeps the places.
pub(in crate::kql) open spec fn covers_within(q: Asked, t: Tabled, s: Stage) -> bool {
    &&& goes_within(s)
    &&& is_apart(t)
    &&& t.stored == Map::<Text, Text>::empty()
    &&& match s.is {
        Does::Where(Some(e)) => covers_where(q, with_places(t), e) && writes(e, beyond_place())
            && valued(e),
        Does::Extend(items) => covers_extend(q, with_places(t), items@) && plain_items(
            s,
            beyond_place(),
        ) && !made_names(t.columns, s).contains(place()),
        Does::Take(_, n) => super::cut::keeps_so_many(n) && t.sorted,
        _ => true,
    }
}

/// Whether it covers a stage, by whether the rows before it have their places.
pub(in crate::kql) open spec fn covers_way(
    ordered: bool,
    before: bool,
    q: Asked,
    t: Tabled,
    s: Stage,
) -> bool {
    if before {
        covers_within(q, t, s)
    } else if ordered && starts(s) {
        covers_placed(q, t, sorts_of(s))
    } else {
        covers_stage(q, t, s)
    }
}

/// Whether it covers the stage with this number: of a run, one that keeps the places, or one
/// for which the order says nothing.
pub(in crate::kql) open spec fn covers_at(
    ordered: bool,
    q: Asked,
    t: Tabled,
    of: Seq<Stage>,
    i: nat,
) -> bool {
    let had = in_run(ordered, of, i);
    let u = real_stages(q, t, of, i);
    &&& had ==> is_apart(u)
    &&& covers_way(ordered, had && !forgets_order(of[i as int]), q, u, of[i as int])
}

/// Whether it covers the first `n` of some stages.
pub(in crate::kql) open spec fn covers_run(
    ordered: bool,
    q: Asked,
    t: Tabled,
    of: Seq<Stage>,
    n: nat,
) -> bool {
    forall|i: nat|
        #![trigger of[i as int]]
        #![trigger real_stages(q, t, of, i)]
        i < n && i < of.len() ==> covers_at(ordered, q, t, of, i)
}

// ------------------------------------------------------------------ the tables of a run
/// A table of the lowering whose rows have their places: its order is that column. What the
/// other claims are said of is the table without an order, whose rows have a column more.
pub(in crate::kql) open spec fn at(table: Table, none: By, places: bool) -> Table {
    if places {
        Table { order: none, ..table }
    } else {
        table
    }
}

/// What the meaning has of its rows.
pub(in crate::kql) open spec fn rows_at(t: Tabled, places: bool) -> Tabled {
    if places {
        with_places(t)
    } else {
        t
    }
}

/// Whether the one column that a table's rows are sorted by is that of their places.
pub(in crate::kql) open spec fn has_place(table: Table) -> bool {
    table.order@.len() == 1 && table.order@[0].0@ == place() && table.order@[0].1 is Asc
}

/// What a step from one table to another says where rows have their places before it, after it
/// or both.
pub(in crate::kql) open spec fn carries_at(
    before: Kql,
    from: Table,
    had: bool,
    after: Kql,
    to: Table,
    has_them: bool,
    q: Asked,
    t: Tabled,
    u: Tabled,
    none: By,
) -> bool {
    &&& carries(
        before,
        at(from, none, had),
        after,
        at(to, none, has_them),
        q,
        rows_at(t, had),
        rows_at(u, has_them),
    )
    &&& has_them && after.s.large().len() == before.s.large().len() ==> has_place(to)
}

/// What the walk of a stage promises, by whether the rows before it have their places.
#[verifier::opaque]
pub(in crate::kql) open spec fn walks_way(
    ordered: bool,
    had: bool,
    before: Kql,
    from: Table,
    after: Kql,
    to: Table,
    s: Stage,
) -> bool {
    forall|q: Asked, w: World, t: Tabled, none: By|
        #![trigger at_work(before, at(from, none, had), q, rows_at(t, had)), sees(q, w)]
        at_work(before, at(from, none, had), q, rows_at(t, had)) && sees(q, w) && none@.len() == 0
            && (had ==> has_place(from)) && covers_way(ordered, had, q, t, s) && ordered
            == order_is_read(q.names) ==> carries_at(
            before,
            from,
            had,
            after,
            to,
            then_placed(ordered, had, s),
            q,
            t,
            real_stage(q, t, s),
            none,
        )
}

/// What the walk of the first `n` stages promises.
#[verifier::opaque]
pub(in crate::kql) open spec fn walks_run(
    ordered: bool,
    before: Kql,
    from: Table,
    after: Kql,
    to: Table,
    places: bool,
    of: Seq<Stage>,
    n: nat,
) -> bool {
    forall|q: Asked, w: World, t: Tabled, none: By|
        #![trigger works(before, from, q, t), sees(q, w), none@.len()]
        works(before, from, q, t) && sees(q, w) && none@.len() == 0 && covers_run(
            ordered,
            q,
            t,
            of,
            n,
        ) && (!places && in_run(ordered, of, n) ==> is_apart(real_stages(q, t, of, n))) && ordered
            == order_is_read(q.names) ==> carries_at(
            before,
            from,
            false,
            after,
            to,
            places,
            q,
            t,
            real_stages(q, t, of, n),
            none,
        )
}

// ------------------------------------------------------------------ the stages and the meaning
/// A stage that is covered leaves what is beside its table, or nothing.
proof fn lemma_way_beside(ordered: bool, had: bool, q: Asked, t: Tabled, s: Stage)
    requires
        covers_way(ordered, had, q, t, s),
    ensures
        real_stage(q, t, s).beside is None || real_stage(q, t, s).beside == t.beside,
{
    if s.is is Sort {
    } else {
        lemma_stage_beside(q, t, s);
    }
}

/// So do some.
proof fn lemma_run_beside(ordered: bool, q: Asked, t: Tabled, of: Seq<Stage>, n: nat)
    requires
        covers_run(ordered, q, t, of, n),
        n <= of.len(),
    ensures
        real_stages(q, t, of, n).beside is None || real_stages(q, t, of, n).beside == t.beside,
    decreases n,
{
    hide(real_stage);
    hide(covers_way);
    if 0 < n {
        let m = (n - 1) as nat;
        lemma_run_beside(ordered, q, t, of, m);
        assert(covers_at(ordered, q, t, of, m));
        lemma_way_beside(
            ordered,
            in_run(ordered, of, m) && !forgets_order(of[m as int]),
            q,
            real_stages(q, t, of, m),
            of[m as int],
        );
    }
}

// ------------------------------------------------------------------ one stage
/// A stage that is walked with no mark of a part too large, and has the earlier marks back.
pub(in crate::kql) proof fn lemma_way_marks(
    ordered: bool,
    had: bool,
    k: Kql,
    clean: Kql,
    from: Table,
    done: Kql,
    to: Table,
    after: Kql,
    of: Stage,
)
    requires
        clean.work == k.work,
        clean.s.follows() == k.s.follows(),
        clean.s.named() == k.s.named(),
        clean.s.large().len() == 0,
        after.work == done.work,
        after.s.follows() == done.s.follows(),
        after.s.named() == done.s.named(),
        after.s.large() == k.s.large() + done.s.large(),
        reads_alike(k, clean),
        reads_alike(done, after),
        walks_way(ordered, had, clean, from, done, to, of),
    ensures
        walks_way(ordered, had, k, from, after, to, of),
{
    hide(real_stage);
    hide(covers_way);
    reveal(walks_way);
    assert forall|q: Asked, w: World, t: Tabled, none: By|
        #![trigger at_work(k, at(from, none, had), q, rows_at(t, had)), sees(q, w)]
        at_work(k, at(from, none, had), q, rows_at(t, had)) && sees(q, w) && none@.len() == 0 && (
        had ==> has_place(from)) && covers_way(ordered, had, q, t, of) && ordered == order_is_read(
            q.names,
        ) implies carries_at(
        k,
        from,
        had,
        after,
        to,
        then_placed(ordered, had, of),
        q,
        t,
        real_stage(q, t, of),
        none,
    ) by {
        lemma_knows_on(k, clean, q);
        assert(at_work(clean, at(from, none, had), q, rows_at(t, had)));
        if done.work < super::MOST_WORK && done.s.large().len() == 0 {
            lemma_knows_on(done, after, q);
        }
        assert(carries_at(
            clean,
            from,
            had,
            done,
            to,
            then_placed(ordered, had, of),
            q,
            t,
            real_stage(q, t, of),
            none,
        ));
    }
}

/// A stage's plan with its place, or a reference to it, gives what the plan does.
#[verifier::spinoff_prover]
pub(in crate::kql) proof fn lemma_way_eased(
    ordered: bool,
    had: bool,
    k: Kql,
    given: Table,
    before: Table,
    done: Kql,
    bare: Table,
    placed: Plan,
    after: Kql,
    to: Table,
    of: Stage,
)
    requires
        given.copies.keeps_none() ==> before.plan == given.plan && before.columns == given.columns
            && before.open == given.open && before.copies.keeps_none() && before.order
            == given.order && before.split == given.split,
        walks_way(ordered, had, k, before, done, bare, of),
        dressed(placed.formal(), bare.plan.formal()),
        to.columns == bare.columns,
        to.open == bare.open,
        to.copies == bare.copies,
        to.order == bare.order,
        typed_split(bare.split@) ==> typed_split(to.split@),
        done.s.follows() == after.s.follows(),
        after.s.large().len() >= done.s.large().len(),
        after.work >= done.work,
        reads_alike(done, after),
        to.plan == placed && after.s.named() == done.s.named() || exists|name: Text|
            !is_named(done.s.named(), name) && name != "main"@ && after.s.named()
                == done.s.named().push((name, placed.formal())) && #[trigger] refers(
                to.plan.formal(),
                name,
            ),
    ensures
        walks_way(ordered, had, k, given, after, to, of),
{
    hide(real_stage);
    hide(covers_way);
    hide(carries);
    hide(stands);
    reveal(walks_way);
    let has_them = then_placed(ordered, had, of);
    assert forall|q: Asked, w: World, t: Tabled, none: By|
        #![trigger at_work(k, at(given, none, had), q, rows_at(t, had)), sees(q, w)]
        at_work(k, at(given, none, had), q, rows_at(t, had)) && sees(q, w) && none@.len() == 0 && (
        had ==> has_place(given)) && covers_way(ordered, had, q, t, of) && ordered == order_is_read(
            q.names,
        ) implies carries_at(
        k,
        given,
        had,
        after,
        to,
        has_them,
        q,
        t,
        real_stage(q, t, of),
        none,
    ) by {
        let u = real_stage(q, t, of);
        assert(at_work(k, at(before, none, had), q, rows_at(t, had)));
        assert(carries_at(k, before, had, done, bare, has_them, q, t, u, none));
        lemma_way_beside(ordered, had, q, t, of);
        lemma_eased_at(
            k,
            at(given, none, had),
            at(before, none, had),
            done,
            at(bare, none, has_them),
            placed,
            after,
            at(to, none, has_them),
            q,
            rows_at(t, had),
            rows_at(u, has_them),
        );
        if has_them && after.s.large().len() == k.s.large().len() {
            lemma_carries_marks(
                k,
                at(before, none, had),
                done,
                at(bare, none, has_them),
                q,
                rows_at(t, had),
                rows_at(u, has_them),
            );
            assert(has_place(bare));
        }
    }
}

/// What a step carries leaves every mark.
proof fn lemma_carries_marks(
    k: Kql,
    from: Table,
    after: Kql,
    to: Table,
    q: Asked,
    t: Tabled,
    u: Tabled,
)
    requires
        carries(k, from, after, to, q, t, u),
    ensures
        after.s.large().len() >= k.s.large().len(),
{
}

/// Of rows without places, a stage that begins no run is walked as any other.
pub(in crate::kql) proof fn lemma_way_plain(
    ordered: bool,
    k: Kql,
    from: Table,
    after: Kql,
    to: Table,
    of: Stage,
)
    requires
        walks_stage_by(ordered, k, from, after, to, of),
        !(ordered && starts(of)),
    ensures
        walks_way(ordered, false, k, from, after, to, of),
{
    hide(covers_stage);
    hide(shape_step);
    hide(step);
    reveal(walks_way);
    reveal(walks_stage_by);
    assert forall|q: Asked, w: World, t: Tabled, none: By|
        #![trigger at_work(k, at(from, none, false), q, rows_at(t, false)), sees(q, w)]
        at_work(k, at(from, none, false), q, rows_at(t, false)) && sees(q, w) && none@.len() == 0
            && covers_way(ordered, false, q, t, of) && ordered == order_is_read(
            q.names,
        ) implies carries_at(
        k,
        from,
        false,
        after,
        to,
        false,
        q,
        t,
        real_stage(q, t, of),
        none,
    ) by {
        assert(carries(k, from, after, to, q, t, after_stage(q, t, of)));
        lemma_no_sort(q, t, of);
        assert(!then_placed(ordered, false, of));
    }
}

/// A `sort` that is covered as a stage of its own is one whose order nothing reads, and there
/// it is not what the meaning says; of every other stage it is.
proof fn lemma_no_sort(q: Asked, t: Tabled, of: Stage)
    requires
        !(of.is is Sort),
    ensures
        after_stage(q, t, of) == real_stage(q, t, of),
{
}

/// Of rows with their places nothing is said of a stage that does not keep them.
pub(in crate::kql) proof fn lemma_way_beyond(
    ordered: bool,
    k: Kql,
    from: Table,
    after: Kql,
    to: Table,
    of: Stage,
)
    requires
        !goes_within(of),
    ensures
        walks_way(ordered, true, k, from, after, to, of),
{
    reveal(walks_way);
}

// ------------------------------------------------------------------ the places go
/// The plan that takes the places away gives the rows without them.
#[verifier::spinoff_prover]
pub(in crate::kql) proof fn lemma_places_go(
    from: formal::Json,
    to: formal::Json,
    gone: Seq<String>,
    named: Seq<(Text, formal::Json)>,
    q: Asked,
    t: Tabled,
)
    requires
        gives(from, named, q, with_places(t)),
        is_apart(t),
        t.stored == Map::<Text, Text>::empty(),
        gone.len() == 1 && gone[0]@ == place(),
        is_node(
            to,
            "map"@,
            seq![("input"@, from), ("set"@, each_pair(Seq::empty())), ("drop"@, each(gone))],
        ),
    ensures
        gives(to, named, q, t),
{
    assert forall|w: World, p: means_as::Plan, here: Scope|
        says_plan(to, p) && runs(q, w, named) && stood(t, here) implies #[trigger] gives_so(
        q,
        t,
        w,
        p,
        here,
    ) by {
        lemma_drops(to, from, gone, p);
        let input = *p->Map_input;
        lemma_gives(from, named, q, with_places(t), w, input, here.part(0));
        lemma_places_drop(q, t, w, p, here);
    }
    reveal(gives);
}

/// The same of a run.
#[verifier::spinoff_prover]
proof fn lemma_places_drop(q: Asked, t: Tabled, w: World, p: means_as::Plan, here: Scope)
    requires
        p matches means_as::Plan::Map { input, set, keep, drop } && set.len() == 0 && keep is None
            && drop.like.len() == 0 && drop.names.len() == 1 && drop.names[0] == place()
            && gives_so(q, with_places(t), w, *input, here.part(0)),
        is_apart(t),
        t.stored == Map::<Text, Text>::empty(),
    ensures
        gives_so(q, t, w, p, here),
{
    if let means_as::Plan::Map { input, set, keep, drop } = p {
        let values = |row: Record| Seq::<Value>::empty();
        let good = |row: Record| true;
        lemma_map_on(w, p, here, values, good);
        if let Ok(rows) = table(w, *input, here.part(0)) {
            let out = bare_rows(rows);
            assert(placed(t.may)(Ok(out)));
            let (kept, nums) = choose|kept: Seq<Record>, nums: Seq<int>| #[trigger]
                are_put(out, kept, nums) && goes_up(nums) && (t.may)(Ok(kept));
            let made = table(w, p, here)->Ok_0;
            assert forall|i: int| 0 <= i < kept.len() implies #[trigger] bare_rows(made)[i]
                == kept[i] && fits_row(q, t, kept[i]) by {
                let row = rows[i].row;
                assert(out[i] == row);
                assert(row == put(kept[i], nums[i]));
                lemma_put_less(kept[i], nums[i]);
                let none = Seq::new(set.len(), |k: int| (set[k].0, values(row)[k]));
                assert(none =~= Seq::empty());
                assert(set_on(row, set, keep, drop, values(row)) == staying(row, keep, drop)) by {
                    reveal_with_fuel(over, 1);
                }
                lemma_staying_dropped(row, drop);
                let a = |c: (Text, Value)| !(|name: Text| drop.names.contains(name))(c.0);
                let b = |c: (Text, Value)| !is_place()(c.0);
                assert forall|j: int| 0 <= j < row.len() implies a(#[trigger] row[j]) == b(
                    row[j],
                ) by {
                    assert(drop.names.contains(row[j].0) <==> row[j].0 == place());
                }
                lemma_filter_alike(row, a, b);
                assert(staying(row, keep, drop) == less(row, is_place()));
                assert(fits_row(q, with_places(t), out[i]));
                lemma_unplaced_fits(q, t, kept[i], nums[i]);
            }
            assert(bare_rows(made) =~= kept);
        }
    }
}

/// A row fits where it does with its place.
proof fn lemma_unplaced_fits(q: Asked, t: Tabled, row: Record, n: int)
    requires
        fits_row(q, with_places(t), put(row, n)),
        in_order(row),
        found(t.columns, place()) is None,
        t.stored == Map::<Text, Text>::empty(),
    ensures
        fits_row(q, t, row),
{
    lemma_with_map(row, place(), Value::Int(n));
    assert forall|name: Text| #[trigger]
        found(t.columns, name) == Some(Type::Str) && q.names.contains(name) implies as_map(
        row,
    ).contains_key(kept_as(t.stored, name)) && !(one(
        as_map(row)[kept_as(t.stored, name)],
    ) is Missing) by {
        assert(found(with_places(t).columns, name) == Some(Type::Str));
        assert(name != place());
        assert(kept_as(t.stored, name) == name);
    }
}

/// Before a stage for which the order says nothing, and at the end, the places go.
pub(in crate::kql) proof fn lemma_run_dropped(
    ordered: bool,
    k: Kql,
    from: Table,
    after: Kql,
    was: Table,
    to: Table,
    of: Seq<Stage>,
    n: nat,
)
    requires
        walks_run(ordered, k, from, after, was, true, of, n),
        in_run(ordered, of, n),
        was.order@.len() > 0 ==> has_no_order(was, to),
    ensures
        walks_run(ordered, k, from, after, to, false, of, n),
{
    hide(covers_run);
    hide(real_stages);
    reveal(walks_run);
    assert forall|q: Asked, w: World, t: Tabled, none: By|
        #![trigger works(k, from, q, t), sees(q, w), none@.len()]
        works(k, from, q, t) && sees(q, w) && none@.len() == 0 && covers_run(ordered, q, t, of, n)
            && is_apart(real_stages(q, t, of, n)) && ordered == order_is_read(
            q.names,
        ) implies carries_at(
        k,
        from,
        false,
        after,
        to,
        false,
        q,
        t,
        real_stages(q, t, of, n),
        none,
    ) by {
        let u = real_stages(q, t, of, n);
        assert(carries_at(k, from, false, after, was, true, q, t, u, none));
        if after.s.large().len() == k.s.large().len() {
            lemma_dropped_at(k, from, after, was, to, q, t, u, none);
        }
    }
}

/// What a table without its order drops: the places, and no more.
pub(in crate::kql) proof fn lemma_order_dropped(was: Table, to: Table) -> (gone: Seq<String>)
    requires
        has_place(was),
        has_no_order(was, to),
    ensures
        gone.len() == 1,
        gone[0]@ == place(),
        is_node(
            to.plan.formal(),
            "map"@,
            seq![
                ("input"@, was.plan.formal()),
                ("set"@, each_pair(Seq::empty())),
                ("drop"@, each(gone)),
            ],
        ),
{
    let gone = choose|gone: Seq<String>| #[trigger]
        names_order(gone, was.order@) && is_node(
            to.plan.formal(),
            "map"@,
            seq![
                ("input"@, was.plan.formal()),
                ("set"@, each_pair(Seq::empty())),
                ("drop"@, each(gone)),
            ],
        );
    assert(gone[0]@ == was.order@[0].0@);
    gone
}

/// The same at one table.
pub(in crate::kql) proof fn lemma_dropped_at(
    k: Kql,
    from: Table,
    after: Kql,
    was: Table,
    to: Table,
    q: Asked,
    t: Tabled,
    u: Tabled,
    none: By,
)
    requires
        carries_at(k, from, false, after, was, true, q, t, u, none),
        after.s.large().len() == k.s.large().len(),
        none@.len() == 0,
        is_apart(u),
        has_no_order(was, to),
    ensures
        carries(k, from, after, to, q, t, u),
{
    let gone = lemma_order_dropped(was, to);
    let between = at(was, none, true);
    if after.work < super::MOST_WORK {
        assert(at_work(after, between, q, with_places(u)));
        assert(at_work(after, to, q, u));
        if stands(after, between, q, with_places(u)) {
            lemma_places_go(was.plan.formal(), to.plan.formal(), gone, after.s.named(), q, u);
        }
    } else {
        assert(!had_room(k, after));
    }
}

// ------------------------------------------------------------------ the loop
/// No stage makes nothing.
pub(in crate::kql) proof fn lemma_run_begun(ordered: bool, k: Kql, table: Table, of: Seq<Stage>)
    ensures
        walks_run(ordered, k, table, k, table, false, of, 0),
{
    reveal(walks_run);
}

/// One stage after the first `n`.
#[verifier::spinoff_prover]
pub(in crate::kql) proof fn lemma_run_more(
    ordered: bool,
    k: Kql,
    from: Table,
    mid: Kql,
    between: Table,
    after: Kql,
    to: Table,
    of: Seq<Stage>,
    n: nat,
)
    requires
        n < of.len(),
        mid.work < super::MOST_WORK,
        after.s.large().len() >= mid.s.large().len(),
        ({
            let had = in_run(ordered, of, n) && !forgets_order(of[n as int]);
            &&& walks_run(ordered, k, from, mid, between, had, of, n)
            &&& walks_way(ordered, had, mid, between, after, to, of[n as int])
        }),
    ensures
        walks_run(ordered, k, from, after, to, in_run(ordered, of, n + 1), of, n + 1),
{
    hide(real_stage);
    hide(covers_way);
    hide(stands);
    hide(knows);
    hide(given_everywhere);
    reveal(walks_way);
    reveal(walks_run);
    let s = of[n as int];
    let had = in_run(ordered, of, n) && !forgets_order(s);
    let has_them = in_run(ordered, of, n + 1);
    assert(has_them == then_placed(ordered, had, s));
    assert forall|q: Asked, w: World, t: Tabled, none: By|
        #![trigger works(k, from, q, t), sees(q, w), none@.len()]
        works(k, from, q, t) && sees(q, w) && none@.len() == 0 && covers_run(
            ordered,
            q,
            t,
            of,
            n + 1,
        ) && ordered == order_is_read(q.names) implies carries_at(
        k,
        from,
        false,
        after,
        to,
        has_them,
        q,
        t,
        real_stages(q, t, of, n + 1),
        none,
    ) by {
        assert(covers_run(ordered, q, t, of, n));
        assert(covers_at(ordered, q, t, of, n));
        let u = real_stages(q, t, of, n);
        assert(carries_at(k, from, false, mid, between, had, q, t, u, none));
        lemma_run_beside(ordered, q, t, of, n);
        if mid.s.large().len() == k.s.large().len() {
            assert(at_work(mid, at(between, none, had), q, rows_at(u, had)));
            let v = real_stage(q, u, s);
            assert(v == real_stages(q, t, of, n + 1));
            assert(carries_at(mid, between, had, after, to, has_them, q, u, v, none));
            if after.s.large().len() == mid.s.large().len() {
                lemma_carries_on(
                    k,
                    from,
                    mid,
                    at(between, none, had),
                    after,
                    at(to, none, has_them),
                    q,
                    t,
                    rows_at(u, had),
                    rows_at(v, has_them),
                );
            }
        }
    }
}

/// After the last stage no column is there for a copy alone, and outside a run none for an order.
pub(in crate::kql) proof fn lemma_run_ended(
    ordered: bool,
    k: Kql,
    from: Table,
    after: Kql,
    last: Table,
    to: Table,
    places: bool,
    of: Seq<Stage>,
    n: nat,
)
    requires
        walks_run(ordered, k, from, after, last, places, of, n),
        after.work < super::MOST_WORK,
        last.copies.keeps_none() && (places || last.order@.len() == 0) ==> to == last,
    ensures
        walks_run(ordered, k, from, after, to, places, of, n),
{
    hide(covers_run);
    hide(real_stages);
    reveal(walks_run);
    assert forall|q: Asked, w: World, t: Tabled, none: By|
        #![trigger works(k, from, q, t), sees(q, w), none@.len()]
        works(k, from, q, t) && sees(q, w) && none@.len() == 0 && covers_run(ordered, q, t, of, n)
            && (!places && in_run(ordered, of, n) ==> is_apart(real_stages(q, t, of, n))) && ordered
            == order_is_read(q.names) implies carries_at(
        k,
        from,
        false,
        after,
        to,
        places,
        q,
        t,
        real_stages(q, t, of, n),
        none,
    ) by {
        let u = real_stages(q, t, of, n);
        assert(carries_at(k, from, false, after, last, places, q, t, u, none));
        if after.s.large().len() == k.s.large().len() {
            assert(at_work(after, at(last, none, places), q, rows_at(u, places)));
        }
    }
}

// ------------------------------------------------------------------ what each stage promises
/// What the walk of a stage promises of rows with their places and of ones without.
pub(in crate::kql) open spec fn walks_ways(
    ordered: bool,
    before: Kql,
    from: Table,
    after: Kql,
    to: Table,
    s: Stage,
) -> bool {
    &&& walks_way(ordered, false, before, from, after, to, s)
    &&& walks_way(ordered, true, before, from, after, to, s)
}

/// The same where it is more than what the walk of any stage says.
pub(in crate::kql) open spec fn walks_in_run(
    ordered: bool,
    before: Kql,
    from: Table,
    after: Kql,
    to: Table,
    s: Stage,
) -> bool {
    &&& ordered && starts(s) ==> walks_way(ordered, false, before, from, after, to, s)
    &&& goes_within(s) ==> walks_way(ordered, true, before, from, after, to, s)
}

pub(in crate::kql) proof fn lemma_ways(
    ordered: bool,
    k: Kql,
    from: Table,
    after: Kql,
    to: Table,
    s: Stage,
)
    requires
        walks_stage_by(ordered, k, from, after, to, s),
        walks_in_run(ordered, k, from, after, to, s),
    ensures
        walks_ways(ordered, k, from, after, to, s),
{
    if !(ordered && starts(s)) {
        lemma_way_plain(ordered, k, from, after, to, s);
    }
    if !goes_within(s) {
        lemma_way_beyond(ordered, k, from, after, to, s);
    }
}

/// [`lemma_way_eased`] of both.
pub(in crate::kql) proof fn lemma_ways_eased(
    ordered: bool,
    k: Kql,
    given: Table,
    before: Table,
    done: Kql,
    bare: Table,
    placed: Plan,
    after: Kql,
    to: Table,
    of: Stage,
)
    requires
        given.copies.keeps_none() ==> before.plan == given.plan && before.columns == given.columns
            && before.open == given.open && before.copies.keeps_none() && before.order
            == given.order && before.split == given.split,
        walks_ways(ordered, k, before, done, bare, of),
        dressed(placed.formal(), bare.plan.formal()),
        to.columns == bare.columns,
        to.open == bare.open,
        to.copies == bare.copies,
        to.order == bare.order,
        typed_split(bare.split@) ==> typed_split(to.split@),
        done.s.follows() == after.s.follows(),
        after.s.large().len() >= done.s.large().len(),
        after.work >= done.work,
        reads_alike(done, after),
        to.plan == placed && after.s.named() == done.s.named() || exists|name: Text|
            !is_named(done.s.named(), name) && name != "main"@ && after.s.named()
                == done.s.named().push((name, placed.formal())) && #[trigger] refers(
                to.plan.formal(),
                name,
            ),
    ensures
        walks_ways(ordered, k, given, after, to, of),
{
    lemma_way_eased(ordered, false, k, given, before, done, bare, placed, after, to, of);
    lemma_way_eased(ordered, true, k, given, before, done, bare, placed, after, to, of);
}

/// `where` keeps the places.
#[verifier::spinoff_prover]
pub(in crate::kql) proof fn lemma_where_within(
    ordered: bool,
    k: Kql,
    from: Table,
    after: Kql,
    to: Table,
    s: Stage,
)
    requires
        s.is matches Does::Where(e) && (e matches Some(e) ==> forall|none: By|
            none@.len() == 0 ==> walks_where(
                k,
                #[trigger] at(from, none, true),
                after,
                at(to, none, true),
                e,
            )),
        to.order == from.order,
    ensures
        walks_in_run(ordered, k, from, after, to, s),
{
    hide(stands);
    hide(covers_where);
    reveal(walks_way);
    if let Does::Where(Some(e)) = s.is {
        assert forall|q: Asked, w: World, t: Tabled, none: By|
            #![trigger at_work(k, at(from, none, true), q, rows_at(t, true)), sees(q, w)]
            at_work(k, at(from, none, true), q, rows_at(t, true)) && sees(q, w) && none@.len() == 0
                && has_place(from) && covers_way(ordered, true, q, t, s) && ordered
                == order_is_read(q.names) implies carries_at(
            k,
            from,
            true,
            after,
            to,
            true,
            q,
            t,
            real_stage(q, t, s),
            none,
        ) by {
            let (u, v) = (with_places(t), real_stage(q, t, s));
            let b = at(to, none, true);
            assert(walks_where(k, at(from, none, true), after, b, e));
            let may = then(u.may, where_rows(q, u, e));
            assert(carries(k, at(from, none, true), after, b, q, u, with_rows(u, may)));
            assert forall|f: Fate<Seq<Record>>| #[trigger] may(f) implies (with_places(v).may)(
                f,
            ) by {
                lemma_where_placed(q, t, e, f);
            }
            lemma_wider_step(
                k,
                at(from, none, true),
                after,
                b,
                q,
                u,
                with_rows(u, may),
                with_places(v),
            );
        }
    }
}

/// A step that gives what one meaning allows gives what a wider one does.
pub(in crate::kql) proof fn lemma_wider_step(
    k: Kql,
    from: Table,
    after: Kql,
    to: Table,
    q: Asked,
    t: Tabled,
    u: Tabled,
    v: Tabled,
)
    requires
        carries(k, from, after, to, q, t, u),
        u.columns == v.columns,
        u.open == v.open,
        u.stored == v.stored,
        u.given == v.given,
        u.beside == v.beside,
        forall|f: Fate<Seq<Record>>| #[trigger] (u.may)(f) ==> (v.may)(f),
    ensures
        carries(k, from, after, to, q, t, v),
{
    if after.s.large().len() == k.s.large().len() && stands(after, to, q, u) {
        lemma_wider_table(to.plan.formal(), after.s.named(), q, u, v);
    }
}

/// `serialize` changes no row.
pub(in crate::kql) proof fn lemma_serialize_within(
    ordered: bool,
    k: Kql,
    table: Table,
    after: Kql,
    s: Stage,
)
    requires
        s.is is Serialize,
        goes_on(k, after),
    ensures
        walks_in_run(ordered, k, table, after, table, s),
{
    reveal(walks_way);
    assert forall|q: Asked, w: World, t: Tabled, none: By|
        #![trigger at_work(k, at(table, none, true), q, rows_at(t, true)), sees(q, w)]
        at_work(k, at(table, none, true), q, rows_at(t, true)) && sees(q, w) && none@.len() == 0
            && has_place(table) && covers_way(ordered, true, q, t, s) && ordered == order_is_read(
            q.names,
        ) implies carries_at(
        k,
        table,
        true,
        after,
        table,
        true,
        q,
        t,
        real_stage(q, t, s),
        none,
    ) by {
        let (one, u) = (at(table, none, true), with_places(t));
        lemma_at_work_on(k, after, one, q, u);
        if stands(k, one, q, u) {
            lemma_more_named(one.plan.formal(), k.s.named(), after.s.named(), q, u);
        }
        assert(real_stage(q, t, s) == t);
    }
}

/// `extend` keeps the places.
#[verifier::spinoff_prover]
pub(in crate::kql) proof fn lemma_extend_within(
    ordered: bool,
    k: Kql,
    from: Table,
    after: Kql,
    to: Table,
    s: Stage,
)
    requires
        s.is matches Does::Extend(items) && forall|none: By|
            none@.len() == 0 ==> walks_extend(
                k,
                #[trigger] at(from, none, true),
                after,
                at(to, none, true),
                items@,
            ),
        to.order == from.order,
    ensures
        walks_in_run(ordered, k, from, after, to, s),
{
    hide(stands);
    reveal(walks_way);
    assert forall|q: Asked, w: World, t: Tabled, none: By|
        #![trigger at_work(k, at(from, none, true), q, rows_at(t, true)), sees(q, w)]
        at_work(k, at(from, none, true), q, rows_at(t, true)) && sees(q, w) && none@.len() == 0
            && has_place(from) && covers_way(ordered, true, q, t, s) && ordered == order_is_read(
            q.names,
        ) implies carries_at(k, from, true, after, to, true, q, t, real_stage(q, t, s), none) by {
        let (u, v) = (with_places(t), real_stage(q, t, s));
        let (a, b) = (at(from, none, true), at(to, none, true));
        assert(walks_stage(k, a, after, b, s));
        assert(covers_stage(q, u, s));
        let made = after_stage(q, u, s);
        assert(carries(k, a, after, b, q, u, made));
        lemma_same_extend(q, u, t, s);
        lemma_extend_parts(q, t, s);
        lemma_wider_step(k, a, after, b, q, u, made, with_places(v));
    }
}

/// What `extend` makes of rows with their places is what it makes of the rows, with them.
#[verifier::spinoff_prover]
proof fn lemma_extend_parts(q: Asked, t: Tabled, s: Stage)
    requires
        covers_within(q, t, s),
        s.is is Extend,
    ensures
        ({
            let (made, v) = (after_stage(q, with_places(t), s), with_places(real_stage(q, t, s)));
            &&& forall|f: Fate<Seq<Record>>| #[trigger] (made.may)(f) ==> (v.may)(f)
            &&& made.columns == v.columns
            &&& made.open == v.open
            &&& made.stored == v.stored
            &&& made.given == v.given
            &&& made.beside == v.beside
        }),
{
    let u = with_places(t);
    let (made, v) = (after_stage(q, u, s), with_places(real_stage(q, t, s)));
    lemma_same_extend(q, u, t, s);
    lemma_same_extend(q, u, u, s);
    assert forall|f: Fate<Seq<Record>>| #[trigger] (made.may)(f) implies (v.may)(f) by {
        lemma_extend_placed(q, t, s, f);
    }
}

/// A `sort` begins a run.
#[verifier::spinoff_prover]
pub(in crate::kql) proof fn lemma_starts(
    ordered: bool,
    k: Kql,
    from: Table,
    after: Kql,
    to: Table,
    s: Stage,
)
    requires
        starts(s),
        has_place(to),
        forall|none: By|
            none@.len() == 0 ==> walks_placed(k, from, after, #[trigger] at(to, none, true), s),
    ensures
        walks_in_run(ordered, k, from, after, to, s),
{
    hide(covers_stage);
    hide(stands);
    reveal(walks_way);
    assert forall|q: Asked, w: World, t: Tabled, none: By|
        #![trigger at_work(k, at(from, none, false), q, rows_at(t, false)), sees(q, w)]
        ordered && at_work(k, at(from, none, false), q, rows_at(t, false)) && sees(q, w)
            && none@.len() == 0 && covers_way(ordered, false, q, t, s) && ordered == order_is_read(
            q.names,
        ) implies carries_at(k, from, false, after, to, true, q, t, real_stage(q, t, s), none) by {
        assert(walks_placed(k, from, after, at(to, none, true), s));
        assert(real_stage(q, t, s) == sorted(q, t, s));
    }
}

/// The table without an order is any that has none.
pub(in crate::kql) proof fn lemma_any_none(
    k: Kql,
    from: Table,
    after: Kql,
    bare: Table,
    to: Table,
    s: Stage,
)
    requires
        walks_placed(k, from, after, bare, s),
        bare.order@.len() == 0,
        to.order@.len() == 0,
        to == (Table { order: to.order, ..bare }),
    ensures
        walks_placed(k, from, after, to, s),
{
    hide(covers_placed);
}

// ------------------------------------------------------------------ the loop over the stages
/// What the loop keeps: the first `n` are walked, or one of all makes rows of a list and
/// nothing is said of any.
pub(in crate::kql) open spec fn run_so_far(
    ordered: bool,
    before: Kql,
    from: Table,
    after: Kql,
    to: Table,
    places: bool,
    of: Seq<Stage>,
    n: nat,
    lists: bool,
) -> bool {
    !lists ==> walks_run(ordered, before, from, after, to, places, of, n)
}

/// The other promise is of a table without an order, of which none goes.
pub(in crate::kql) proof fn lemma_so_far_still(
    ordered: bool,
    k: Kql,
    from: Table,
    mid: Kql,
    had: Table,
    left: Table,
    of: Seq<Stage>,
    n: nat,
    lists: bool,
)
    requires
        so_far(ordered, k, from, mid, had, of, n, lists),
        mid.work < super::MOST_WORK,
        had.order@.len() == 0 ==> left == had,
    ensures
        so_far(ordered, k, from, mid, left, of, n, lists),
{
    hide(covers_stages);
    hide(after_stages);
    reveal(so_far);
    if !lists {
        assert forall|q: Asked, w: World, t: Tabled|
            #![trigger works(k, from, q, t), sees(q, w)]
            works(k, from, q, t) && sees(q, w) && covers_stages(q, t, of, n) && ordered
                == order_is_read(q.names) implies carries(
            k,
            from,
            mid,
            left,
            q,
            t,
            after_stages(q, t, of, n),
        ) by {
            assert(carries(k, from, mid, had, q, t, after_stages(q, t, of, n)));
        }
    }
}

/// The places go before a stage for which the order says nothing.
pub(in crate::kql) proof fn lemma_run_forgot(
    ordered: bool,
    k: Kql,
    from: Table,
    mid: Kql,
    had: Table,
    left: Table,
    of: Seq<Stage>,
    n: nat,
    lists: bool,
)
    requires
        n < of.len(),
        run_so_far(ordered, k, from, mid, had, in_run(ordered, of, n), of, n, lists),
        mid.work < super::MOST_WORK,
        if forgets_order(of[n as int]) {
            (had.order@.len() == 0 ==> left == had) && (had.order@.len() > 0 ==> has_no_order(
                had,
                left,
            ))
        } else {
            left == had
        },
    ensures
        run_so_far(
            ordered,
            k,
            from,
            mid,
            left,
            in_run(ordered, of, n) && !forgets_order(of[n as int]),
            of,
            n,
            lists,
        ),
{
    if !lists && forgets_order(of[n as int]) {
        if in_run(ordered, of, n) {
            lemma_run_dropped(ordered, k, from, mid, had, left, of, n);
        } else {
            lemma_run_ended(ordered, k, from, mid, had, left, false, of, n);
        }
    }
}

/// One stage more, with what was too large before it put back after it.
pub(in crate::kql) proof fn lemma_run_on(
    ordered: bool,
    k: Kql,
    from: Table,
    mid: Kql,
    between: Table,
    clean: Kql,
    done: Kql,
    after: Kql,
    to: Table,
    of: Seq<Stage>,
    n: nat,
    lists: bool,
)
    requires
        n < of.len(),
        run_so_far(
            ordered,
            k,
            from,
            mid,
            between,
            in_run(ordered, of, n) && !forgets_order(of[n as int]),
            of,
            n,
            lists,
        ),
        mid.work < super::MOST_WORK,
        clean.work == mid.work,
        clean.s.follows() == mid.s.follows(),
        clean.s.named() == mid.s.named(),
        clean.s.large().len() == 0,
        after.work == done.work,
        after.s.follows() == done.s.follows(),
        after.s.named() == done.s.named(),
        after.s.large() == mid.s.large() + done.s.large(),
        reads_alike(mid, clean),
        reads_alike(done, after),
        !lists ==> walks_ways(ordered, clean, between, done, to, of[n as int]),
    ensures
        run_so_far(ordered, k, from, after, to, in_run(ordered, of, n + 1), of, n + 1, lists),
{
    if !lists {
        let had = in_run(ordered, of, n) && !forgets_order(of[n as int]);
        lemma_way_marks(ordered, had, mid, clean, between, done, to, after, of[n as int]);
        lemma_run_more(ordered, k, from, mid, between, after, to, of, n);
    }
}

/// Where the loop ends after all stages.
pub(in crate::kql) proof fn lemma_run_over(
    ordered: bool,
    k: Kql,
    from: Table,
    after: Kql,
    last: Table,
    to: Table,
    of: Seq<Stage>,
    lists: bool,
)
    requires
        run_so_far(
            ordered,
            k,
            from,
            after,
            last,
            in_run(ordered, of, of.len()),
            of,
            of.len(),
            lists,
        ),
        lists ==> expands(of),
        after.work < super::MOST_WORK,
        last.copies.keeps_none() ==> to == last,
    ensures
        walks_run(ordered, k, from, after, to, in_run(ordered, of, of.len()), of, of.len()),
{
    let places = in_run(ordered, of, of.len());
    if lists {
        lemma_run_not_covered(ordered, k, from, after, to, places, of);
    } else {
        lemma_run_ended(ordered, k, from, after, last, to, places, of, of.len());
    }
}

/// Of a pipeline with a stage that makes rows of a list that may be a copy nothing is covered.
proof fn lemma_run_not_covered(
    ordered: bool,
    k: Kql,
    from: Table,
    after: Kql,
    to: Table,
    places: bool,
    of: Seq<Stage>,
)
    requires
        expands(of),
    ensures
        walks_run(ordered, k, from, after, to, places, of, of.len()),
{
    hide(real_stages);
    reveal(walks_run);
    reveal(expands);
    let i = choose|i: int| 0 <= i < of.len() && makes_lists((#[trigger] of[i]).is);
    assert forall|q: Asked, t: Tabled| !covers_run(ordered, q, t, of, of.len()) by {
        if covers_run(ordered, q, t, of, of.len()) {
            assert(covers_at(ordered, q, t, of, i as nat));
            lemma_one_not_covered(q, real_stages(q, t, of, i as nat), of[i]);
        }
    }
}

} // verus!
