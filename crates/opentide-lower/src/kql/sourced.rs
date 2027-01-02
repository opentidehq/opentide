//! What the tables of a workspace give (#5243): the plan that the lowering makes of a table's
//! name, and that it gives the rows KQL's meaning allows of that table.
//!
//! An event's row has the module's names for its time and its table, and lacks a text that
//! the event has not. KQL has both otherwise, so a `map` above the source sets those columns
//! that the query names ([`all_kept`]). Here is that the `map` sets just these.
//!
//! What is asked of the events ([`fits_table`]) is that a `string` column holds no list, as in
//! Kusto none does.
//!
//! Only ghost code: a normal build has none of it.
//!
//! Verus: pending #5243
use super::staged::typed_split;
use std::collections::BTreeSet;

use opentide_kql::CatalogRef;
use opentide_semantics::canonical::get;
use opentide_semantics::env::{Crumb, Event, Scope, Site, Tuple, as_map, taken};
use opentide_semantics::equation::{ref_is, source_is};
use opentide_semantics::json as formal;
use opentide_semantics::keys::{first_in, last_in};
use opentide_semantics::meaning::{World, reached, table};
use opentide_semantics::module as means_as;
use opentide_semantics::nodes::{self, event_row, fits_name, staying};
use opentide_semantics::value::{Record, Text, Value, column, in_order, one, over};
use opentide_semantics::words::Clock;
use vstd::prelude::*;

use super::calling_tables::{covers_table_call, is_own_table, lemma_call_shape};
use super::datatable::covers_written;
use super::extended::all_own;
use super::found_alone::sees_all;
use super::frame::{
    given_always, given_everywhere, given_holds, goes_on, had_room, known, reads_alike,
};
use super::matched::lemma_join_step;
use super::meaning::tables::finds::{searched, searched_name, tags};
#[cfg(verus_keep_ghost)]
use super::meaning::tables::named::items_of;
use super::meaning::tables::rows::{
    Rows, any_order, events_of, exactly, has_column, in_any_order, in_order_of, reorders,
};
use super::meaning::tables::shapes::{item_types, shape_step};
use super::meaning::tables::{
    self, Kept, all_kept, as_kql_has, clock_name, kept_value, let_asks, named_apart, named_table,
    on_row, own_kept, part_columns, source, staged, step, tabled, texts_kept, unbound,
    with_suffixed, workspace, workspace_columns,
};
use super::meaning::{Asked, Bound, Tabled, found, kept_as, loose, outside};
#[cfg(verus_keep_ghost)]
use super::printed::{covers_print, lemma_print_shape, printable};
use super::projected::lemma_made_columns;
#[cfg(verus_keep_ghost)]
use super::ranged::{covers_points, lemma_range_shape};
use super::sorted::{
    blends, commutes, lemma_along, lemma_blends_itself, order_is_read, settles, sorts,
};
use super::staged::{
    after_stage, after_stages, all_apart, all_fit, at_work, bare, bare_rows, covers_stage,
    covers_stages, extends, fits_row, gives, gives_so, in_window, is_in, lemma_gives,
    lemma_more_named, lemma_placed_plan, lemma_stage_beside, moves_on, runs, sees, stands, stood,
    walks_stages, works,
};
use super::tree::{
    Body, Does, Expr, Join, Let, Name, Of, Primary, Query, Says, Source, Stage, Stands, Tabular,
    Union,
};
use super::types::{Table, Type};
use super::united::{covers_union, lemma_union_begins, lemma_union_step};
use super::{Held, Kql, Made};
use crate::esql::value::doubled;
use crate::form::{Plan, Term, Value as _};
use crate::made::nodes::{lemma_map_says, lemma_ref_says, map_says, pairs_say};
use crate::made::{call_json, dressed, each, says_plan, says_term};
use crate::made::{lemma_under, module_says};
use crate::session::{Lowered, Refused, is_named, refers};
use crate::told::applied::{
    lemma_column_there, lemma_event_row_in_order, lemma_keys, lemma_over_in_order, lemma_over_map,
    lemma_with_map,
};
use crate::told::either::lemma_first_there;
use crate::told::plans::lemma_node;
use crate::told::rows::{lemma_map_on, set_on, within};
use crate::told::{
    gives as term_gives, lemma_all_stay, lemma_plain_gives, lemma_text_worth, worth,
};

#[cfg(verus_keep_ghost)]
use super::frame::goes_with;
verus! {

// ------------------------------------------------------------------ what the lowering knows
/// The columns of a table that the catalogue knows all of.
pub(in crate::kql) uninterp spec fn catalog_says(of: CatalogRef, name: Text) -> Option<
    Seq<(Text, Type)>,
>;

/// The columns that it has for one table that it does not know all of.
pub(in crate::kql) uninterp spec fn catalog_lists(of: CatalogRef, name: Text) -> Option<
    Seq<(Text, Type)>,
>;

/// Whether its tables are those of advanced hunting.
pub(in crate::kql) uninterp spec fn hunts(of: CatalogRef) -> bool;

/// The names that a query, or who reads its rows, writes.
pub(in crate::kql) uninterp spec fn names_of_query(of: BTreeSet<String>) -> Set<Text>;

/// The names of such a set, one after the other.
pub(in crate::kql) uninterp spec fn spelled_of(of: BTreeSet<String>) -> Seq<Text>;

/// The names that KQL has for the module's own columns.
pub(in crate::kql) open spec fn own_fields(hunting: bool) -> Map<Text, Text> {
    let all = Map::empty().insert("TimeGenerated"@, "$time"@).insert("Type"@, "$source"@);
    if hunting {
        all.insert("Timestamp"@, "$time"@)
    } else {
        all
    }
}

/// Whether a table of a `let` that is made, by where the `let` is written, is what the
/// meaning has of it: any `ref` of its plan's name gives what the meaning allows.
pub(in crate::kql) open spec fn is_kept_so(
    named: Seq<(Text, formal::Json)>,
    q: Asked,
    one: (usize, Made),
) -> bool {
    let (at, made) = (one.0 as int, one.1);
    let t = let_table(q, q.lets[at]);
    &&& q.lets.contains_key(at)
    &&& t.columns == known(made.columns@)
    &&& t.open == made.open
    &&& t.stored == Map::<Text, Text>::empty()
    &&& made.order@.len() == 0
    &&& typed_split(made.split@)
    &&& made.copies.keeps_none()
    &&& forall|j: formal::Json| #[trigger] refers(j, made.plan@) ==> gives(j, named, q, t)
}

/// Whether each table of a `let` that is made is.
#[verifier::opaque]
pub(in crate::kql) open spec fn remembers(
    named: Seq<(Text, formal::Json)>,
    made: Seq<(usize, Made)>,
    q: Asked,
) -> bool {
    forall|i: int| 0 <= i < made.len() ==> is_kept_so(named, q, #[trigger] made[i])
}

/// Whether each body that the reader of the theorem gives as covered is so: it sorts
/// nothing and its pipeline is covered. Asked of [`unbound`], which is the same wherever in
/// a query a meaning is asked.
#[verifier::opaque]
pub(in crate::kql) open spec fn sound(u: Asked) -> bool {
    forall|given: Map<nat, Bound>, t: Tabular| #[trigger]
        (u.reads)(given, t) ==> reads_well(Asked { given, ..u }, t)
}

/// Whether the first column of a pipeline may be read in an expression: the pipeline is
/// covered and sorts nothing, no parameter of a function with a value is at hand, its rows may
/// come in any order, since the engine picks any of several, and its first column is known, of
/// one type, and among the names of the query where it is a `string`. Of a `dynamic` column a
/// list of one value would be that value.
pub(in crate::kql) open spec fn reads_well(q: Asked, t: Tabular) -> bool {
    let u = piped(q, t);
    &&& !super::sorted::sorts(t.stages@)
    &&& covers_tabular(q, t)
    &&& gives_no_value(q.given)
    &&& any_order(u)
    &&& !u.untold
    &&& u.columns.len() > 0
    &&& !loose(u.columns[0].1)
    &&& doubled(u.columns[0].0) == u.columns[0].0
    &&& u.columns[0].1 == Type::Str ==> q.names.contains(u.columns[0].0)
}

/// Whether no number of the query stands for a value.
pub(in crate::kql) open spec fn gives_no_value(given: Map<nat, Bound>) -> bool {
    forall|n: nat| #[trigger] given.dom().contains(n) ==> !(given[n] is Value)
}

/// What the walk of a pipeline that an expression reads promises, where it had room: the walk
/// of the expression goes on, and the plan gives what the pipeline means outside of any row.
pub(in crate::kql) open spec fn walks_body(before: Kql, after: Kql, r: Table, of: Tabular) -> bool {
    forall|q: Asked, w: World|
        #![trigger at_hand(hand(before), unbound(q)), sees(q, w)]
        at_hand(hand(before), unbound(q)) && sees(q, w) && gives_no_value(q.given)
            && covers_tabular(outside(q), of) ==> {
            let u = piped(outside(q), of);
            &&& goes_with(unbound(q), before, after)
            &&& u.columns == known(r.columns@)
            &&& u.stored == Map::<Text, Text>::empty()
            &&& r.order@.len() == 0
            &&& gives(r.plan.formal(), after.s.named(), outside(q), u)
        }
}

/// What the tables of a query are read by, as a walk holds it: the plans with a name, the
/// tables of `let`s that are made, the names, whether their order is read, the catalogue and
/// the rows of the profile.
pub(in crate::kql) type Hand = (
    Seq<(Text, formal::Json)>,
    Seq<(usize, Made)>,
    BTreeSet<String>,
    bool,
    CatalogRef,
    crate::profile::RowsSay,
    BTreeSet<String>,
);

/// That of a walk.
pub(in crate::kql) open spec fn hand(k: Kql) -> Hand {
    (k.s.named(), k.made@, *k.names, k.ordered, *k.catalog, k.s.follows().says().rows, *k.told)
}

/// Whether what a walk holds is what a query, asked as [`unbound`], has of its tables: all
/// that [`knows`] asks but the parameters. An expression is asked with it, so that a
/// `toscalar` in it may read a table.
#[verifier::opaque]
pub(in crate::kql) open spec fn at_hand(h: Hand, u: Asked) -> bool {
    &&& sound(u)
    &&& remembers(h.0, h.1, u)
    &&& u.rows == h.5
    &&& u.names == names_of_query(h.2)
    &&& h.3 == order_is_read(u.names)
    &&& u.fields == own_fields(hunts(h.4))
    &&& forall|name: Text| #[trigger] (u.catalog)(name) == catalog_says(h.4, name)
    &&& forall|name: Text| #[trigger] (u.listed)(name) == catalog_lists(h.4, name)
    &&& u.spelled == spelled_of(h.6)
    &&& u.told == names_of_query(h.6)
}

/// A walk that knows what a meaning is asked with has it at hand.
pub(in crate::kql) proof fn lemma_at_hand(k: Kql, q: Asked)
    requires
        knows(k, q),
    ensures
        at_hand(hand(k), unbound(q)),
{
    reveal(at_hand);
    lemma_remembers_alike(k.s.named(), k.made@, q, unbound(q));
    let u = unbound(q);
    assert forall|name: Text| #[trigger] (u.catalog)(name) == catalog_says(*k.catalog, name) by {
        assert((q.catalog)(name) == catalog_says(*k.catalog, name));
    }
    assert forall|name: Text| #[trigger] (u.listed)(name) == catalog_lists(*k.catalog, name) by {
        assert((q.listed)(name) == catalog_lists(*k.catalog, name));
    }
}

/// The other way, with the parameters.
pub(in crate::kql) proof fn lemma_knows_at_hand(k: Kql, q: Asked)
    requires
        at_hand(hand(k), unbound(q)),
        given_everywhere(k.given@, q.given, q, k.s.named()),
    ensures
        knows(k, q),
{
    reveal(at_hand);
    lemma_remembers_alike(k.s.named(), k.made@, unbound(q), q);
    let u = unbound(q);
    assert forall|name: Text| #[trigger] (q.catalog)(name) == catalog_says(*k.catalog, name) by {
        assert((u.catalog)(name) == catalog_says(*k.catalog, name));
    }
    assert forall|name: Text| #[trigger] (q.listed)(name) == catalog_lists(*k.catalog, name) by {
        assert((u.listed)(name) == catalog_lists(*k.catalog, name));
    }
}

/// What is at hand is so still once more plans have names.
pub(in crate::kql) proof fn lemma_hand_on(was: Hand, is: Hand, u: Asked)
    requires
        at_hand(was, u),
        extends(was.0, is.0),
        is == (is.0, was.1, was.2, was.3, was.4, was.5, was.6),
    ensures
        at_hand(is, u),
{
    reveal(at_hand);
    lemma_remembers_on(was.0, is.0, was.1, u);
}

/// A step that only gives more plans names keeps whatever was at hand.
pub(in crate::kql) proof fn lemma_hand_kept(before: Kql, after: Kql)
    requires
        extends(before.s.named(), after.s.named()),
        after.s.follows() == before.s.follows(),
        after.made@ == before.made@,
        after.names == before.names,
        after.told == before.told,
        after.ordered == before.ordered,
        after.catalog == before.catalog,
    ensures
        super::frame::keeps_hand(before, after),
{
    assert forall|u: Asked| at_hand(hand(before), u) implies #[trigger] at_hand(hand(after), u) by {
        lemma_hand_on(hand(before), hand(after), u);
    }
}

/// What was at hand before a body was walked is at hand after it: by the names, catalogue and
/// order of before, with the tables that the walk of the body made, or none of them.
pub(in crate::kql) proof fn lemma_hand_back(before: Kql, done: Kql, after: Kql, u: Asked)
    requires
        at_hand(hand(before), u),
        at_hand(hand(done), u),
        after.made@.len() == 0 || after.made@ == done.made@,
        after.s.named() == done.s.named(),
        after.s.follows() == before.s.follows(),
        after.names == before.names,
        after.told == before.told,
        after.ordered == before.ordered,
        after.catalog == before.catalog,
    ensures
        at_hand(hand(after), u),
{
    reveal(at_hand);
    reveal(remembers);
}

/// Where the reader gives no body, that holds: so the theorem says what it did of a query
/// that reads no table in an expression.
proof fn check_no_body_is_sound(q: Asked)
    requires
        forall|given: Map<nat, Bound>, t: Tabular| !#[trigger] (q.reads)(given, t),
    ensures
        sound(q),
        sound(unbound(q)),
{
    reveal(sound);
}

/// Whether a meaning is asked with what the lowering knows.
pub(in crate::kql) open spec fn knows(k: Kql, q: Asked) -> bool {
    &&& sound(unbound(q))
    &&& remembers(k.s.named(), k.made@, q)
    &&& q.rows == k.s.follows().says().rows
    &&& q.names == names_of_query(*k.names)
    &&& k.ordered == order_is_read(q.names)
    &&& q.fields == own_fields(hunts(*k.catalog))
    &&& forall|name: Text| #[trigger] (q.catalog)(name) == catalog_says(*k.catalog, name)
    &&& forall|name: Text| #[trigger] (q.listed)(name) == catalog_lists(*k.catalog, name)
    &&& q.spelled == spelled_of(*k.told)
    &&& q.told == names_of_query(*k.told)
    &&& given_everywhere(k.given@, q.given, q, k.s.named())
}

/// The tables that are made are what they were, once more plans have names.
proof fn lemma_remembers_on(
    was: Seq<(Text, formal::Json)>,
    is: Seq<(Text, formal::Json)>,
    made: Seq<(usize, Made)>,
    q: Asked,
)
    requires
        remembers(was, made, q),
        extends(was, is),
    ensures
        remembers(is, made, q),
{
    reveal(remembers);
    assert forall|i: int| 0 <= i < made.len() implies is_kept_so(is, q, #[trigger] made[i]) by {
        assert(is_kept_so(was, q, made[i]));
        let t = let_table(q, q.lets[made[i].0 as int]);
        assert forall|j: formal::Json| #[trigger] refers(j, made[i].1.plan@) implies gives(
            j,
            is,
            q,
            t,
        ) by {
            lemma_more_named(j, was, is, q, t);
        }
    }
}

/// What it knows it knows still, once more plans have names and more tables are made.
pub(in crate::kql) proof fn lemma_knows_on(before: Kql, after: Kql, q: Asked)
    requires
        knows(before, q),
        after.names == before.names,
        after.told == before.told,
        after.ordered == before.ordered,
        after.catalog == before.catalog,
        super::frame::hand_goes(unbound(q), before, after),
        after.given@ == before.given@,
        after.s.follows() == before.s.follows(),
        extends(before.s.named(), after.s.named()),
    ensures
        knows(after, q),
{
    lemma_at_hand(before, q);
    let (was, is) = (before.s.named(), after.s.named());
    super::frame::lemma_given_always_later(before.given@, q.given, q, was, is);
    assert(at_hand(hand(after), unbound(q)));
    lemma_knows_at_hand(after, q);
}

/// The tables that are made are the same to whatever asks their `let`s the same: what a
/// function's body is asked as differs in its parameters, which no `let` of the top level reads.
pub(in crate::kql) proof fn lemma_remembers_alike(
    named: Seq<(Text, formal::Json)>,
    made: Seq<(usize, Made)>,
    q: Asked,
    p: Asked,
)
    requires
        unbound(p) == unbound(q),
    ensures
        remembers(named, made, q) == remembers(named, made, p),
{
    reveal(remembers);
    assert(p.lets == unbound(p).lets && q.lets == unbound(q).lets);
    assert forall|i: int| 0 <= i < made.len() implies is_kept_so(named, q, #[trigger] made[i])
        == is_kept_so(named, p, made[i]) by {
        let t = let_table(q, q.lets[made[i].0 as int]);
        let u = let_table(p, p.lets[made[i].0 as int]);
        assert(u == (Tabled { given: u.given, ..t }));
        assert(t == (Tabled { given: t.given, ..u }));
        assert forall|j: formal::Json| #[trigger] refers(j, made[i].1.plan@) implies gives(
            j,
            named,
            q,
            t,
        ) == gives(j, named, p, u) by {
            assert(alike(q, p)) by {
                assert(alike(q, unbound(q)) && alike(p, unbound(p)));
            }
            if gives(j, named, q, t) {
                lemma_gives_alike(j, named, q, p, t, u);
            }
            if gives(j, named, p, u) {
                lemma_gives_alike(j, named, p, q, u, t);
            }
        }
    }
    if remembers(named, made, q) {
        assert forall|i: int| 0 <= i < made.len() implies is_kept_so(
            named,
            p,
            #[trigger] made[i],
        ) by {
            assert(is_kept_so(named, q, made[i]));
        }
    }
    if remembers(named, made, p) {
        assert forall|i: int| 0 <= i < made.len() implies is_kept_so(
            named,
            q,
            #[trigger] made[i],
        ) by {
            assert(is_kept_so(named, p, made[i]));
        }
    }
}

/// Where nothing is given, whatever a walk holds will do.
proof fn lemma_nothing_given(given: Seq<(usize, Held)>, q: Asked, named: Seq<(Text, formal::Json)>)
    requires
        q.given == Map::<nat, Bound>::empty(),
    ensures
        given_everywhere(given, q.given, q, named),
{
    reveal(given_always);
    reveal(given_holds);
}

// ------------------------------------------------------------------ what is covered
/// Whether the events of a table are ones that KQL's could be: each has its columns in
/// order, each once, and no list in a `string` column.
pub(in crate::kql) open spec fn fits_table(
    q: Asked,
    name: Text,
    columns: Seq<(Text, Type)>,
) -> bool {
    forall|i: int|
        0 <= i < q.events.len() && (#[trigger] q.events[i]).source == name ==> event_fits(
            q.events[i],
            columns,
        )
}

/// The same of one event.
pub(in crate::kql) open spec fn event_fits(v: Event, columns: Seq<(Text, Type)>) -> bool {
    &&& in_order(v.fields)
    &&& forall|i: int|
        0 <= i < columns.len() && (#[trigger] columns[i]).1 == Type::Str ==> !(one(
            column(Value::Map(event_row(v)), columns[i].0),
        ) is List)
}

/// Whether a source reads the events of the table of this name and no others: a module's
/// name may be a pattern, and one with `-` leaves a source out.
pub(in crate::kql) open spec fn is_plain_name(name: Text) -> bool {
    &&& !name.contains('*')
    &&& !(name.len() > 0 && name[0] == '-')
}

/// Whether the proof covers a table of the workspace.
pub(in crate::kql) open spec fn covers_workspace(q: Asked, name: Text) -> bool {
    &&& is_plain_name(name)
    &&& workspace_columns(q, name) matches Some(columns) && fits_table(q, name, columns) && forall|
        i: int,
    |
        0 <= i < columns.len() ==> doubled((#[trigger] columns[i]).0) == columns[i].0
}

/// Whether the proof covers what a pipeline begins with. One in it has no `sort`: what a
/// pipeline has of it are the rows as KQL gives them.
pub(in crate::kql) open spec fn covers_source(q: Asked, of: Source) -> bool
    decreases of,
{
    match of.is {
        Primary::Named(name) => match name.stands {
            Stands::Nothing => covers_workspace(q, name.text@),
            Stands::Let(one) => match one.of {
                Of::Table(value) => q.lets.contains_key(one.at.start as int)
                    && q.lets[one.at.start as int] == value && !sorts(value.stages@)
                    && covers_tabular(unbound(q), value),
                _ => false,
            },
            _ => false,
        },
        Primary::Of(inner) => !sorts(inner.stages@) && covers_tabular(q, inner),
        Primary::Once(inner) => !sorts(inner.stages@) && covers_tabular(q, inner),
        Primary::Written(columns, values) => covers_written(q, columns@, values@),
        Primary::Union(u) => covers_union(q, None, u),
        Primary::Print(items) => covers_print(q, items@),
        Primary::Call(e) => covers_table_call(q, *e),
        Primary::Points(name, from, to, by) => covers_points(q, name@, *from, *to, *by),
        _ => false,
    }
}

/// Whether it covers a pipeline.
pub(in crate::kql) open spec fn covers_tabular(q: Asked, of: Tabular) -> bool
    decreases of,
{
    &&& covers_source(q, *of.source)
    &&& forall|i: int|
        0 <= i < of.stages@.len() ==> covers_stage(
            q,
            after_stages(q, source(q, *of.source), of.stages@, i as nat),
            #[trigger] of.stages@[i],
        )
    &&& sees_all(q, source(q, *of.source), of.stages@)
    &&& settles(q, source(q, *of.source), of.stages@)
}

/// What the lowering makes of a pipeline: what the meaning says of it, but that each `sort` is
/// left out.
pub(in crate::kql) open spec fn piped(q: Asked, of: Tabular) -> Tabled {
    after_stages(q, source(q, *of.source), of.stages@, of.stages@.len())
}

/// What a step that makes a table promises, where the meaning is of `t`.
pub(in crate::kql) open spec fn makes(
    before: Kql,
    after: Kql,
    r: Table,
    q: Asked,
    t: Tabled,
) -> bool {
    &&& after.s.large().len() >= before.s.large().len()
    &&& after.s.large().len() == before.s.large().len() ==> {
        &&& moves_on(before, after)
        &&& works(after, r, q, t)
        &&& had_room(before, after) ==> stands(after, r, q, t)
    }
}

/// What the walk of a pipeline's beginning promises.
pub(in crate::kql) open spec fn walks_source(
    before: Kql,
    after: Kql,
    r: Table,
    of: Source,
) -> bool {
    forall|q: Asked, w: World|
        #![trigger knows(before, q), sees(q, w)]
        knows(before, q) && sees(q, w) && all_apart(before.s.named()) && covers_source(q, of)
            ==> makes(before, after, r, q, source(q, of))
}

/// What a `let` of a table stands for, where a pipeline begins with its name.
pub(in crate::kql) open spec fn let_table(q: Asked, value: Tabular) -> Tabled {
    Tabled { given: q.given, ..tabled(unbound(q), value) }
}

/// What the walk of such a table promises.
pub(in crate::kql) open spec fn walks_let_table(
    before: Kql,
    after: Kql,
    r: Table,
    one: Let,
    value: Tabular,
) -> bool {
    forall|q: Asked, w: World|
        #![trigger knows(before, q), sees(q, w)]
        knows(before, q) && sees(q, w) && all_apart(before.s.named()) && q.lets.contains_key(
            one.at.start as int,
        ) && q.lets[one.at.start as int] == value && !sorts(value.stages@) && covers_tabular(
            unbound(q),
            value,
        ) ==> makes(before, after, r, q, let_table(q, value))
}

/// What the walk of a pipeline does.
pub(in crate::kql) open spec fn walks_tabular(
    before: Kql,
    after: Kql,
    r: Table,
    of: Tabular,
) -> bool {
    forall|q: Asked, w: World|
        #![trigger knows(before, q), sees(q, w)]
        knows(before, q) && sees(q, w) && all_apart(before.s.named()) && covers_tabular(q, of)
            ==> makes(before, after, r, q, piped(q, of))
}

// ------------------------------------------------------------------ the columns that are set
/// Whether a term gives what a column is set to, of every row.
pub(in crate::kql) open spec fn reads_kept(t: Term, k: Kept) -> bool {
    forall|w: World, at: Scope| #[trigger] worth(w, t, at, kept_value(k, at.row))
}

/// Whether columns are set to these.
pub(in crate::kql) open spec fn sets_kept(set: Seq<(String, Term)>, of: Seq<Kept>) -> bool {
    &&& set.len() == of.len()
    &&& forall|i: int|
        0 <= i < set.len() ==> (#[trigger] set[i]).0@ == of[i].name && reads_kept(set[i].1, of[i])
}

/// The module's own columns.
pub(in crate::kql) open spec fn first_kept(q: Asked, columns: Seq<(Text, Type)>) -> Seq<Kept> {
    own_kept(q, columns, clock_name(q, columns)) + own_kept(q, columns, "Type"@)
}

pub(in crate::kql) proof fn lemma_own_column(t: Term, of: Text)
    requires
        forall|x: means_as::Term| #[trigger]
            says_term(t.formal(), x) ==> x == means_as::Term::Field(of, None),
    ensures
        reads_kept(t, Kept { name: of, of, is_text: false }),
{
    let k = Kept { name: of, of, is_text: false };
    assert forall|w: World, at: Scope| #[trigger] worth(w, t, at, kept_value(k, at.row)) by {
        assert forall|x: means_as::Term| #[trigger] says_term(t.formal(), x) implies term_gives(
            w,
            x,
            at,
            kept_value(k, at.row),
        ) by {
            lemma_plain_gives(w, x, at, kept_value(k, at.row));
        }
    }
}

pub(in crate::kql) proof fn lemma_text_or_empty(t: Term, value: Term, other: Term, of: Text)
    requires
        forall|x: means_as::Term| #[trigger]
            says_term(value.formal(), x) ==> x == means_as::Term::Field(of, None),
        forall|w: World, at: Scope| #[trigger] worth(w, other, at, Value::Str(Seq::empty())),
        t.formal() == call_json("coalesce"@, each(seq![value, other])),
        forall|x: means_as::Term| #[trigger]
            says_term(t.formal(), x) ==> (x matches means_as::Term::Call(f, xs, false)
                && crate::made::terms_say(each(seq![value, other]), xs)
                && crate::made::says_function(call_json("coalesce"@, each(seq![value, other])), f)),
    ensures
        reads_kept(t, Kept { name: of, of, is_text: true }),
{
    let k = Kept { name: of, of, is_text: true };
    let raw = Kept { name: of, of, is_text: false };
    lemma_own_column(value, of);
    assert forall|w: World, at: Scope| #[trigger] worth(w, t, at, kept_value(k, at.row)) by {
        let v = kept_value(raw, at.row);
        assert(worth(w, value, at, v));
        assert(worth(w, other, at, Value::Str(Seq::empty())));
        lemma_first_there(w, t, value, other, at, v, Value::Str(Seq::empty()));
    }
}

/// The first columns that are set are the module's own.
pub(in crate::kql) proof fn lemma_own_first(
    k: Kql,
    columns: Seq<(Text, Type)>,
    clock: Text,
    set: Seq<(String, Term)>,
)
    requires
        clock == if hunts(*k.catalog) && has_column(columns, "Timestamp"@) {
            "Timestamp"@
        } else {
            "TimeGenerated"@
        },
        ({
            let names = names_of_query(*k.names);
            let a = names.contains(clock) && has_column(columns, clock);
            let b = names.contains("Type"@) && has_column(columns, "Type"@);
            let n = if a {
                1int
            } else {
                0
            };
            &&& set.len() == n + if b {
                1int
            } else {
                0
            }
            &&& a ==> set[0].0@ == clock && reads_kept(
                set[0].1,
                Kept { name: "$time"@, of: "$time"@, is_text: false },
            )
            &&& b ==> set[n].0@ == "Type"@ && reads_kept(
                set[n].1,
                Kept { name: "$source"@, of: "$source"@, is_text: false },
            )
        }),
    ensures
        forall|q: Asked| #[trigger]
            knows(k, q) ==> sets_kept(set, first_kept(q, columns) + texts_kept(q, columns, 0)),
{
    reveal_strlit("Timestamp");
    reveal_strlit("TimeGenerated");
    reveal_strlit("Type");
    assert("Timestamp"@.len() == 9 && "TimeGenerated"@.len() == 13 && "Type"@.len() == 4);
    assert forall|q: Asked| #[trigger] knows(k, q) implies sets_kept(
        set,
        first_kept(q, columns) + texts_kept(q, columns, 0),
    ) by {
        assert(q.fields.dom().contains("Timestamp"@) == hunts(*k.catalog));
        assert(clock_name(q, columns) == clock);
        assert(q.fields[clock] == "$time"@ && q.fields["Type"@] == "$source"@);
        assert(q.fields.dom().contains(clock) && q.fields.dom().contains("Type"@));
        let of = first_kept(q, columns) + texts_kept(q, columns, 0);
        assert forall|i: int| 0 <= i < set.len() implies (#[trigger] set[i]).0@ == of[i].name
            && reads_kept(set[i].1, of[i]) by {
            let plain = Kept { name: of[i].of, of: of[i].of, is_text: false };
            assert(reads_kept(set[i].1, plain));
            assert forall|w: World, at: Scope| #[trigger]
                worth(w, set[i].1, at, kept_value(of[i], at.row)) by {
                assert(kept_value(of[i], at.row) == kept_value(plain, at.row));
                assert(worth(w, set[i].1, at, kept_value(plain, at.row)));
            }
        }
    }
}

/// The columns that every table has are set to be there where the query names them.
pub(in crate::kql) proof fn lemma_own_named(
    k: Kql,
    listed: Seq<(Text, Type)>,
    clock: Text,
    made: Seq<(Text, Type)>,
)
    requires
        clock == if hunts(*k.catalog) && has_column(listed, "Timestamp"@) {
            "Timestamp"@
        } else {
            "TimeGenerated"@
        },
        ({
            let names = names_of_query(*k.names);
            let timed = if names.contains(clock) && !has_column(listed, clock) {
                listed.push((clock, Type::Time))
            } else {
                listed
            };
            made == if names.contains("Type"@) && !has_column(timed, "Type"@) {
                timed.push(("Type"@, Type::Str))
            } else {
                timed
            }
        }),
    ensures
        forall|q: Asked| #[trigger]
            knows(k, q) ==> part_columns(q, listed) == with_suffixed(
                q.spelled,
                made,
                q.spelled.len(),
            ),
{
    reveal_strlit("Timestamp");
    reveal_strlit("TimeGenerated");
    reveal_strlit("Type");
    assert("Timestamp"@.len() == 9 && "TimeGenerated"@.len() == 13 && "Type"@.len() == 4);
    assert forall|q: Asked| #[trigger] knows(k, q) implies part_columns(q, listed) == with_suffixed(
        q.spelled,
        made,
        q.spelled.len(),
    ) by {
        assert(q.fields.dom().contains("Timestamp"@) == hunts(*k.catalog));
        assert(clock_name(q, listed) == clock);
    }
}

/// One column more is looked at.
pub(in crate::kql) proof fn lemma_one_text(
    k: Kql,
    columns: Seq<(Text, Type)>,
    n: nat,
    before: Seq<(String, Term)>,
    after: Seq<(String, Term)>,
)
    requires
        n < columns.len(),
        forall|q: Asked| #[trigger]
            knows(k, q) ==> sets_kept(before, first_kept(q, columns) + texts_kept(q, columns, n)),
        ({
            let (name, ty) = columns[n as int];
            if ty == Type::Str && name != "Type"@ && names_of_query(*k.names).contains(name) {
                &&& after.len() == before.len() + 1
                &&& after.drop_last() == before
                &&& after.last().0@ == name
                &&& reads_kept(after.last().1, Kept { name, of: name, is_text: true })
            } else {
                after == before
            }
        }),
    ensures
        forall|q: Asked| #[trigger]
            knows(k, q) ==> sets_kept(
                after,
                first_kept(q, columns) + texts_kept(q, columns, n + 1),
            ),
{
    assert forall|q: Asked| #[trigger] knows(k, q) implies sets_kept(
        after,
        first_kept(q, columns) + texts_kept(q, columns, n + 1),
    ) by {
        let was = first_kept(q, columns) + texts_kept(q, columns, n);
        let is = first_kept(q, columns) + texts_kept(q, columns, n + 1);
        assert(sets_kept(before, was));
        assert forall|i: int| 0 <= i < after.len() implies (#[trigger] after[i]).0@ == is[i].name
            && reads_kept(after[i].1, is[i]) by {
            if i < before.len() {
                assert(after[i] == before[i]);
                assert(is[i] == was[i]);
            }
        }
    }
}

// ------------------------------------------------------------------ what the plan reads
/// Whether a plan reads the events of a source, each with these columns set.
pub(in crate::kql) open spec fn reads_events(j: formal::Json, name: Text, kept: Seq<Kept>) -> bool {
    forall|p: means_as::Plan| #[trigger]
        says_plan(j, p) ==> if kept.len() == 0 {
            is_source(p, name)
        } else {
            is_kept_source(p, name, kept)
        }
}

/// Whether a plan is a source of this name, of the run's own window by the events' time.
pub(in crate::kql) open spec fn is_source(p: means_as::Plan, name: Text) -> bool {
    p matches means_as::Plan::Source { names, clock, window } && names == seq![name] && clock
        == means_as::Choice::Set(Clock::Time) && window is Run
}

/// Whether a plan sets these columns above one.
pub(in crate::kql) open spec fn is_kept_source(
    p: means_as::Plan,
    name: Text,
    kept: Seq<Kept>,
) -> bool {
    p matches means_as::Plan::Map { input, set, keep, drop } && is_source(*input, name)
        && keep is None && drop.names.len() == 0 && drop.like.len() == 0 && set.len() == kept.len()
        && forall|i: int|
        0 <= i < set.len() ==> (#[trigger] set[i]).0 == kept[i].name && gives_kept(
            set[i].1,
            kept[i],
        )
}

/// Whether a term of a module gives what a column is set to.
pub(in crate::kql) open spec fn gives_kept(x: means_as::Term, k: Kept) -> bool {
    forall|w: World, at: Scope| #[trigger] term_gives(w, x, at, kept_value(k, at.row))
}

pub(in crate::kql) proof fn lemma_reads_events(
    k: Kql,
    plan: Plan,
    source: Plan,
    name: Text,
    columns: Seq<(Text, Type)>,
    set: Seq<(String, Term)>,
)
    requires
        forall|q: Asked| #[trigger]
            knows(k, q) ==> sets_kept(
                set,
                first_kept(q, columns) + texts_kept(q, columns, columns.len()),
            ),
        forall|p: means_as::Plan| #[trigger] says_plan(source.formal(), p) ==> is_source(p, name),
        set.len() == 0 ==> plan == source,
        set.len() > 0 ==> crate::made::nodes::is_node(
            plan.formal(),
            "map"@,
            seq![("input"@, source.formal()), ("set"@, crate::made::each_pair(set))],
        ),
    ensures
        forall|q: Asked| #[trigger]
            knows(k, q) ==> reads_events(plan.formal(), name, all_kept(q, columns)),
{
    assert forall|q: Asked| #[trigger] knows(k, q) implies reads_events(
        plan.formal(),
        name,
        all_kept(q, columns),
    ) by {
        let kept = all_kept(q, columns);
        assert(sets_kept(set, kept));
        if set.len() > 0 {
            assert forall|p: means_as::Plan| #[trigger]
                says_plan(plan.formal(), p) implies is_kept_source(p, name, kept) by {
                lemma_map_read(plan.formal(), source.formal(), set, p);
                if let means_as::Plan::Map { input, set: made, keep, drop } = p {
                    assert forall|i: int| 0 <= i < made.len() implies (#[trigger] made[i]).0
                        == kept[i].name && gives_kept(made[i].1, kept[i]) by {
                        assert(set[i].0@ == kept[i].name && reads_kept(set[i].1, kept[i]));
                        assert forall|w: World, at: Scope| #[trigger]
                            term_gives(w, made[i].1, at, kept_value(kept[i], at.row)) by {
                            assert(worth(w, set[i].1, at, kept_value(kept[i], at.row)));
                        }
                    }
                }
            }
        }
    }
}

/// A `map` of a draft that only sets columns, as a module has it.
pub(in crate::kql) proof fn lemma_map_read(
    j: formal::Json,
    of: formal::Json,
    set: Seq<(String, Term)>,
    p: means_as::Plan,
)
    requires
        crate::made::nodes::is_node(
            j,
            "map"@,
            seq![("input"@, of), ("set"@, crate::made::each_pair(set))],
        ),
        says_plan(j, p),
    ensures
        p matches means_as::Plan::Map { input, set: made, keep, drop } && says_plan(of, *input)
            && keep is None && drop.names.len() == 0 && drop.like.len() == 0 && made.len()
            == set.len() && forall|i: int|
            0 <= i < made.len() ==> (#[trigger] made[i]).0 == set[i].0@ && says_term(
                set[i].1.formal(),
                made[i].1,
            ),
{
    reveal_strlit("node");
    reveal_strlit("input");
    reveal_strlit("set");
    reveal_strlit("keep");
    reveal_strlit("keep_like");
    reveal_strlit("drop");
    reveal_strlit("drop_like");
    let members = seq![("input"@, of), ("set"@, crate::made::each_pair(set))];
    assert("input"@.len() == 5 && "set"@.len() == 3 && "node"@.len() == 4 && "keep"@.len() == 4
        && "drop"@.len() == 4 && "keep_like"@.len() == 9 && "drop_like"@.len() == 9);
    assert("node"@[0] == 'n' && "keep"@[0] == 'k' && "drop"@[0] == 'd');
    lemma_node(j, "map"@, members);
    assert(members[0].0 == "input"@ && members[1].0 == "set"@);
    assert(get(j, "input"@) == Some(of));
    assert(get(j, "set"@) == Some(crate::made::each_pair(set)));
    assert(get(j, "keep"@) is None);
    assert(get(j, "keep_like"@) is None);
    assert(get(j, "drop"@) is None);
    assert(get(j, "drop_like"@) is None);
    lemma_map_says(j, p);
    if let means_as::Plan::Map { input, set: made, keep, drop } = p {
        let all = crate::made::each_pair(set)->List_0;
        assert(pairs_say(crate::made::each_pair(set), made));
        assert forall|i: int| 0 <= i < made.len() implies (#[trigger] made[i]).0 == set[i].0@
            && says_term(set[i].1.formal(), made[i].1) by {
            assert(all[i] == crate::made::pair(set[i]));
        }
    }
}

// ------------------------------------------------------------------ what it gives
/// A name without `*` fits itself alone.
proof fn lemma_fits_itself(name: Text, of: Text)
    requires
        !name.contains('*'),
    ensures
        fits_name(name, of) == (name == of),
    decreases name.len(),
{
    if name.len() == 0 {
        assert(name == of <==> of.len() == 0) by {
            if of.len() == 0 {
                assert(name =~= of);
            }
        }
    } else {
        assert(name[0] != '*') by {
            assert(name.contains(name[0]));
        }
        assert(!name.skip(1).contains('*')) by {
            if name.skip(1).contains('*') {
                let i = choose|i: int| 0 <= i < name.skip(1).len() && name.skip(1)[i] == '*';
                assert(name[i + 1] == '*');
            }
        }
        if of.len() > 0 {
            lemma_fits_itself(name.skip(1), of.skip(1));
            if name[0] == of[0] && name.skip(1) == of.skip(1) {
                assert(name =~= seq![name[0]] + name.skip(1));
                assert(of =~= seq![of[0]] + of.skip(1));
            }
        }
    }
}

/// Two choices one after the other are one of both.
proof fn lemma_filtered_twice(
    of: Seq<Event>,
    a: spec_fn(Event) -> bool,
    b: spec_fn(Event) -> bool,
    both: spec_fn(Event) -> bool,
)
    requires
        forall|v: Event| #[trigger] both(v) == (a(v) && b(v)),
    ensures
        of.filter(a).filter(b) == of.filter(both),
    decreases of.len(),
{
    reveal(Seq::filter);
    if of.len() > 0 {
        let rest = of.drop_last();
        lemma_filtered_twice(rest, a, b, both);
        let v = of.last();
        assert(both(v) == (a(v) && b(v)));
        if a(v) {
            assert(rest.filter(a).push(v).drop_last() =~= rest.filter(a));
            assert(rest.filter(a).push(v).last() == v);
        }
    }
}

/// What a source gives: the events of its table that the run sees.
proof fn lemma_source_gives(q: Asked, w: World, p: means_as::Plan, at: Scope, name: Text)
    requires
        sees(q, w),
        is_source(p, name),
        is_plain_name(name),
    ensures
        table(w, p, at) matches Ok(rows) && bare_rows(rows) == events_of(q.events, name),
{
    source_is(w, p, at);
    if let means_as::Plan::Source { names, clock, window } = p {
        reveal(reached);
        assert(taken(w.env, clock) == Clock::Time) by {
            reveal(taken);
        }
        let read = |v: Event|
            {
                let time = if Clock::Time is Time {
                    v.time
                } else {
                    v.arrived
                };
                &&& nodes::named(names, v.source)
                &&& match one(opentide_semantics::meaning::time_or_missing(w.run.start)) {
                    Value::Time(t) => t < time || (t == time && first_in(w.run.edges)),
                    _ => true,
                }
                &&& match one(opentide_semantics::meaning::time_or_missing(w.run.end)) {
                    Value::Time(t) => time < t || (t == time && last_in(w.run.edges)),
                    _ => true,
                }
            };
        let a = |v: Event| is_in(w.run, v);
        let b = |v: Event| v.source == name;
        assert forall|v: Event| #[trigger] read(v) == (a(v) && b(v)) by {
            lemma_fits_itself(name, v.source);
            assert(names[0] == name);
        }
        lemma_filtered_twice(w.run.events, a, b, read);
        let rows = table(w, p, at)->Ok_0;
        assert(rows == w.run.events.filter(read).map_values(
            |v: Event| Tuple { row: event_row(v), behind: Set::empty().insert(v.id) },
        ));
        assert(bare_rows(rows) =~= events_of(q.events, name));
    }
}

/// Every order of rows has the one they come in.
proof fn lemma_as_they_come(rows: Seq<Record>)
    ensures
        in_any_order(exactly(Ok(rows)))(Ok(rows)),
{
    let order = Seq::new(rows.len(), |i: int| i);
    assert(opentide_semantics::env::is_order(order, rows.len()));
    assert(in_order_of(rows, order) =~= rows);
    assert(reorders(exactly(Ok(rows)), Ok(rows), order, Ok(rows)));
}

/// What a plan that sets columns above a source gives.
proof fn lemma_kept_gives(
    q: Asked,
    w: World,
    p: means_as::Plan,
    at: Scope,
    name: Text,
    kept: Seq<Kept>,
)
    requires
        sees(q, w),
        is_kept_source(p, name, kept),
        is_plain_name(name),
    ensures
        table(w, p, at) matches Ok(rows) && bare_rows(rows) == events_of(q.events, name).map_values(
            |row: Record| as_kql_has(kept, row),
        ),
{
    if let means_as::Plan::Map { input, set, keep, drop } = p {
        lemma_source_gives(q, w, *input, at.part(0), name);
        let values = |row: Record| Seq::new(kept.len(), |k: int| kept_value(kept[k], row));
        let good = |row: Record| true;
        assert forall|here: Scope, k: int|
            within(here, at) && good(here.row) && 0 <= k < set.len() implies #[trigger] term_gives(
            w,
            set[k].1,
            here,
            values(here.row)[k],
        ) by {
            assert(gives_kept(set[k].1, kept[k]));
        }
        lemma_map_on(w, p, at, values, good);
        let before = table(w, *input, at.part(0))->Ok_0;
        let after = table(w, p, at)->Ok_0;
        let of = events_of(q.events, name);
        let want = of.map_values(|row: Record| as_kql_has(kept, row));
        assert forall|i: int| 0 <= i < want.len() implies #[trigger] bare_rows(after)[i]
            == want[i] by {
            let row = before[i].row;
            assert(bare_rows(before)[i] == row);
            assert(staying(row, keep, drop) == row) by {
                let stays = |c: (Text, Value)|
                    !nodes::names_it(drop, c.0) && match keep {
                        Some(of) => nodes::names_it(of, c.0),
                        None => true,
                    };
                assert forall|j: int| 0 <= j < row.len() implies stays(#[trigger] row[j]) by {
                    assert(!drop.names.contains(row[j].0));
                }
                lemma_all_stay(row, stays);
            }
            assert(Seq::new(set.len(), |k: int| (set[k].0, values(row)[k])) =~= Seq::new(
                kept.len(),
                |k: int| (kept[k].name, kept_value(kept[k], row)),
            ));
        }
        assert(bare_rows(after) =~= want);
    }
}

/// Setting columns to values that are there leaves each of them there.
pub(in crate::kql) proof fn lemma_set_are_there(set: Record, name: Text)
    requires
        forall|i: int| 0 <= i < set.len() ==> !(one((#[trigger] set[i]).1) is Missing),
        exists|i: int| 0 <= i < set.len() && (#[trigger] set[i]).0 == name,
    ensures
        as_map(set).contains_key(name) && !(one(as_map(set)[name]) is Missing),
    decreases set.len(),
{
    lemma_as_map_last(set, name);
    if set.last().0 != name {
        let i = choose|i: int| 0 <= i < set.len() && (#[trigger] set[i]).0 == name;
        assert(set.drop_last()[i] == set[i]);
        assert forall|i: int| 0 <= i < set.drop_last().len() implies !(one(
            (#[trigger] set.drop_last()[i]).1,
        ) is Missing) by {
            assert(set.drop_last()[i] == set[i]);
        }
        lemma_set_are_there(set.drop_last(), name);
    }
}

/// The last of the columns set is what its name has.
pub(in crate::kql) proof fn lemma_as_map_last(set: Record, name: Text)
    requires
        set.len() > 0,
    ensures
        as_map(set) == as_map(set.drop_last()).insert(set.last().0, set.last().1),
{
}

/// A text that is there, and no list, is so however often its only element is asked for.
proof fn lemma_kept_is_there(k: Kept, v: Event, columns: Seq<(Text, Type)>)
    requires
        event_fits(v, columns),
        k.is_text ==> exists|i: int|
            0 <= i < columns.len() && (#[trigger] columns[i]) == (k.of, Type::Str),
        !k.is_text ==> k.of == "$time"@ || k.of == "$source"@,
    ensures
        !(one(kept_value(k, event_row(v))) is Missing),
{
    let row = event_row(v);
    if k.is_text {
        let i = choose|i: int|
            0 <= i < columns.len() && (#[trigger] columns[i]) == (k.of, Type::Str);
        assert(columns[i].1 == Type::Str);
        assert(!(one(column(Value::Map(row), columns[i].0)) is List));
    } else {
        reveal_strlit("$time");
        reveal_strlit("$source");
        reveal_strlit("$id");
        reveal_strlit("$arrived");
        assert("$time"@.len() == 5 && "$source"@.len() == 7 && "$id"@.len() == 3
            && "$arrived"@.len() == 8);
        lemma_event_row_in_order(v);
        let fields = nodes::stored(v.fields);
        let time = opentide_semantics::value::with(fields, "$time"@, Value::Time(v.time));
        let arrived = opentide_semantics::value::with(time, "$arrived"@, Value::Time(v.arrived));
        let id = opentide_semantics::value::with(arrived, "$id"@, Value::Str(v.id));
        lemma_with_map(fields, "$time"@, Value::Time(v.time));
        lemma_with_map(time, "$arrived"@, Value::Time(v.arrived));
        lemma_with_map(arrived, "$id"@, Value::Str(v.id));
        lemma_with_map(id, "$source"@, Value::Str(v.source));
        lemma_column_there(row, k.of);
    }
}

/// Each of the columns that are set is one of these.
proof fn lemma_kept_kinds(q: Asked, columns: Seq<(Text, Type)>, n: nat, hunting: bool)
    requires
        n <= columns.len(),
    ensures
        forall|i: int|
            0 <= i < texts_kept(q, columns, n).len() ==> {
                let k = #[trigger] texts_kept(q, columns, n)[i];
                k.is_text && exists|j: int|
                    0 <= j < columns.len() && (#[trigger] columns[j]) == (k.of, Type::Str)
            },
        forall|j: int|
            0 <= j < n && (#[trigger] columns[j]).1 == Type::Str && q.names.contains(columns[j].0)
                && columns[j].0 != "Type"@ ==> exists|i: int|
                0 <= i < texts_kept(q, columns, n).len() && (#[trigger] texts_kept(
                    q,
                    columns,
                    n,
                )[i]).name == columns[j].0,
    decreases n,
{
    if n > 0 {
        let m = (n - 1) as nat;
        lemma_kept_kinds(q, columns, m, hunting);
        let (was, is) = (texts_kept(q, columns, m), texts_kept(q, columns, n));
        let more = columns[m as int].1 == Type::Str && q.names.contains(columns[m as int].0)
            && columns[m as int].0 != "Type"@;
        assert(more ==> is.last().name == columns[m as int].0 && is.last().of
            == columns[m as int].0);
        assert forall|i: int| 0 <= i < is.len() implies {
            let k = #[trigger] is[i];
            k.is_text && exists|j: int|
                0 <= j < columns.len() && (#[trigger] columns[j]) == (k.of, Type::Str)
        } by {
            if i < was.len() {
                assert(is[i] == was[i]);
            } else {
                assert(columns[m as int] == (is[i].of, Type::Str));
            }
        }
        assert forall|j: int|
            0 <= j < n && (#[trigger] columns[j]).1 == Type::Str && q.names.contains(columns[j].0)
                && columns[j].0 != "Type"@ implies exists|i: int|
            0 <= i < is.len() && (#[trigger] is[i]).name == columns[j].0 by {
            if j < m {
                let i = choose|i: int|
                    0 <= i < was.len() && (#[trigger] was[i]).name == columns[j].0;
                assert(is[i] == was[i]);
            } else {
                assert(is[is.len() - 1].name == columns[j].0);
            }
        }
    }
}

/// A column that is found is one of them.
pub(in crate::kql) proof fn lemma_found_there(columns: Seq<(Text, Type)>, name: Text)
    requires
        found(columns, name) is Some,
    ensures
        exists|i: int|
            0 <= i < columns.len() && #[trigger] columns[i] == (name, found(columns, name)->0),
    decreases columns.len(),
{
    if columns[0].0 == name {
        assert(columns[0] == (name, found(columns, name)->0));
    } else {
        lemma_found_there(columns.drop_first(), name);
        let i = choose|i: int|
            0 <= i < columns.drop_first().len() && #[trigger] columns.drop_first()[i] == (
                name,
                found(columns, name)->0,
            );
        assert(columns[i + 1] == columns.drop_first()[i]);
    }
}

/// The row of an event, as KQL has it, has the texts that KQL says it has.
proof fn lemma_row_fits(q: Asked, k: Kql, name: Text, columns: Seq<(Text, Type)>, v: Event)
    requires
        knows(k, q),
        workspace_columns(q, name) == Some(columns),
        event_fits(v, columns),
        forall|i: int|
            0 <= i < columns.len() ==> doubled((#[trigger] columns[i]).0) == columns[i].0,
    ensures
        fits_row(q, workspace(q, name), as_kql_has(all_kept(q, columns), event_row(v))),
{
    let kept = all_kept(q, columns);
    let row = event_row(v);
    let set = Seq::new(kept.len(), |i: int| (kept[i].name, kept_value(kept[i], row)));
    let made = as_kql_has(kept, row);
    let t = workspace(q, name);
    lemma_kept_kinds(q, columns, columns.len(), true);
    let first = first_kept(q, columns);
    let texts = texts_kept(q, columns, columns.len());
    assert(kept =~= first + texts);
    assert forall|i: int| 0 <= i < first.len() implies !(#[trigger] first[i]).is_text && (
    first[i].of == "$time"@ || first[i].of == "$source"@) by {
        lemma_own_names(q, k, columns);
    }
    assert forall|i: int| 0 <= i < set.len() implies !(one((#[trigger] set[i]).1) is Missing) by {
        if i < first.len() {
            assert(kept[i] == first[i]);
        } else {
            assert(kept[i] == texts[i - first.len()]);
        }
        lemma_kept_is_there(kept[i], v, columns);
    }
    lemma_event_row_in_order(v);
    lemma_over_in_order(row, set);
    lemma_over_map(row, set);
    assert forall|c: Text| #[trigger]
        found(t.columns, c) == Some(Type::Str) && q.names.contains(c) implies as_map(
        made,
    ).contains_key(kept_as(t.stored, c)) && !(one(
        as_map(made)[kept_as(t.stored, c)],
    ) is Missing) by {
        lemma_found_there(columns, c);
        let j = choose|j: int| 0 <= j < columns.len() && #[trigger] columns[j] == (c, Type::Str);
        assert(kept_as(t.stored, c) == c);
        assert(exists|i: int| 0 <= i < set.len() && (#[trigger] set[i]).0 == c) by {
            if c == "Type"@ {
                assert(has_column(columns, c));
                lemma_own_names(q, k, columns);
                let own = own_kept(q, columns, "Type"@);
                let before = own_kept(q, columns, clock_name(q, columns));
                assert(own.len() == 1 && own[0].name == c);
                assert(set[before.len() as int].0 == c);
            } else {
                let i = choose|i: int|
                    0 <= i < texts.len() && (#[trigger] texts[i]).name == columns[j].0;
                assert(kept[first.len() + i] == texts[i]);
                assert(set[first.len() + i].0 == c);
            }
        }
        lemma_set_are_there(set, c);
        assert(as_map(made).contains_key(c) && as_map(made)[c] == as_map(set)[c]);
    }
}

/// The module's own columns are its time and its source.
proof fn lemma_own_names(q: Asked, k: Kql, columns: Seq<(Text, Type)>)
    requires
        knows(k, q),
    ensures
        q.fields.dom().contains("Type"@),
        forall|i: int|
            0 <= i < first_kept(q, columns).len() ==> !(#[trigger] first_kept(
                q,
                columns,
            )[i]).is_text && (first_kept(q, columns)[i].of == "$time"@ || first_kept(
                q,
                columns,
            )[i].of == "$source"@),
{
    reveal_strlit("Timestamp");
    reveal_strlit("TimeGenerated");
    reveal_strlit("Type");
    assert("Timestamp"@.len() == 9 && "TimeGenerated"@.len() == 13 && "Type"@.len() == 4);
}

/// The plan of a table of the workspace gives what the meaning allows of it.
proof fn lemma_events_give(
    k: Kql,
    q: Asked,
    j: formal::Json,
    named: Seq<(Text, formal::Json)>,
    name: Text,
    columns: Seq<(Text, Type)>,
)
    requires
        knows(k, q),
        covers_workspace(q, name),
        workspace_columns(q, name) == Some(columns),
        reads_events(j, name, all_kept(q, columns)),
    ensures
        gives(j, named, q, workspace(q, name)),
{
    reveal(gives);
    let t = workspace(q, name);
    let kept = all_kept(q, columns);
    let of = events_of(q.events, name);
    let want = of.map_values(|row: Record| as_kql_has(kept, row));
    assert forall|w: World, p: means_as::Plan, at: Scope|
        says_plan(j, p) && runs(q, w, named) && stood(t, at) implies #[trigger] gives_so(
        q,
        t,
        w,
        p,
        at,
    ) by {
        if kept.len() == 0 {
            lemma_source_gives(q, w, p, at, name);
            assert forall|i: int| 0 <= i < of.len() implies of[i] == #[trigger] want[i] by {
                assert(Seq::new(kept.len(), |k: int| (kept[k].name, kept_value(kept[k], of[i])))
                    =~= Seq::empty());
            }
            assert(of =~= want);
        } else {
            lemma_kept_gives(q, w, p, at, name, kept);
        }
        lemma_as_they_come(want);
        assert forall|i: int| 0 <= i < want.len() implies fits_row(q, t, #[trigger] want[i]) by {
            let own = |v: Event| v.source == name;
            let mine = q.events.filter(own);
            assert(of[i] == event_row(mine[i]));
            q.events.lemma_filter_contains_rev(own, mine[i]);
            assert(mine.contains(mine[i]));
            broadcast use vstd::seq_lib::group_filter_ensures;

            let at = choose|at: int| 0 <= at < q.events.len() && q.events[at] == mine[i];
            assert(q.events[at].source == name);
            lemma_row_fits(q, k, name, columns, mine[i]);
        }
    }
}

// ------------------------------------------------------------------ the steps of the walk
pub(in crate::kql) proof fn lemma_workspace(
    k: Kql,
    after: Kql,
    r: Table,
    of: Source,
    name: Text,
    columns: Seq<(String, Type)>,
)
    requires
        of.is matches Primary::Named(n) && n.stands is Nothing && n.text@ == name,
        goes_on(k, after),
        forall|q: Asked| #[trigger]
            knows(k, q) ==> workspace_columns(q, name) == Some(known(columns)),
        r.columns@ == columns,
        r.open == (catalog_says(*k.catalog, name) is None),
        r.order@.len() == 0,
        r.split@.len() == 0,
        r.copies.keeps_none(),
        forall|q: Asked| #[trigger]
            knows(k, q) ==> reads_events(r.plan.formal(), name, all_kept(q, known(columns))),
    ensures
        walks_source(k, after, r, of),
{
    assert forall|q: Asked, w: World|
        #![trigger knows(k, q), sees(q, w)]
        knows(k, q) && sees(q, w) && all_apart(k.s.named()) && covers_source(q, of) implies makes(
        k,
        after,
        r,
        q,
        source(q, of),
    ) by {
        assert((q.catalog)(name) == catalog_says(*k.catalog, name));
        assert(source(q, of) == workspace(q, name));
        lemma_knows_on(k, after, q);
        lemma_events_give(k, q, r.plan.formal(), after.s.named(), name, known(columns));
        assert(at_work(after, r, q, workspace(q, name)));
    }
}

/// Any other beginning is not covered.
pub(in crate::kql) proof fn lemma_not_covered(k: Kql, of: Source)
    requires
        match of.is {
            Primary::Named(n) => match n.stands {
                Stands::Nothing => catalog_says(*k.catalog, n.text@) is None && catalog_lists(
                    *k.catalog,
                    n.text@,
                ) is None,
                Stands::Let(one) => !(one.of is Table),
                _ => true,
            },
            Primary::Of(_) => false,
            Primary::Once(_) => false,
            Primary::Written(columns, values) => columns@.len() == 0 || values@.len()
                % columns@.len() != 0 || !named_apart(columns@),
            Primary::Union(_) => false,
            Primary::Print(items) => !printable(items@),
            Primary::Call(e) => !is_own_table(*e),
            Primary::Points(..) => false,
            _ => true,
        },
    ensures
        forall|q: Asked| #[trigger] knows(k, q) ==> !covers_source(q, of),
{
    assert forall|q: Asked| #[trigger] knows(k, q) implies !covers_source(q, of) by {
        if let Primary::Named(n) = of.is {
            assert((q.catalog)(n.text@) == catalog_says(*k.catalog, n.text@));
            assert((q.listed)(n.text@) == catalog_lists(*k.catalog, n.text@));
        }
    }
}

/// A table with its place.
pub(in crate::kql) proof fn lemma_source_placed(
    k: Kql,
    deeper: Kql,
    done: Kql,
    bare: Table,
    after: Kql,
    r: Table,
    of: Source,
)
    requires
        deeper == (Kql { level: deeper.level, ..k }),
        after == (Kql { level: after.level, ..done }),
        walks_source(deeper, done, bare, of),
        dressed(r.plan.formal(), bare.plan.formal()),
        r == (Table { plan: r.plan, ..bare }),
    ensures
        walks_source(k, after, r, of),
{
    assert forall|q: Asked, w: World|
        #![trigger knows(k, q), sees(q, w)]
        knows(k, q) && sees(q, w) && all_apart(k.s.named()) && covers_source(q, of) implies makes(
        k,
        after,
        r,
        q,
        source(q, of),
    ) by {
        lemma_knows_on(k, deeper, q);
        let t = source(q, of);
        assert(makes(deeper, done, bare, q, t));
        if done.work < super::MOST_WORK && done.s.large().len() == k.s.large().len() {
            lemma_knows_on(done, after, q);
        }
        if had_room(k, after) {
            lemma_placed_plan(r.plan.formal(), bare.plan.formal(), done.s.named(), q, t);
        }
    }
}

/// Without a `sort` the walk makes of a pipeline what the meaning does.
proof fn lemma_piped(q: Asked, of: Tabular)
    requires
        covers_tabular(q, of),
        !sorts(of.stages@),
    ensures
        piped(q, of) == tabled(q, of),
{
    lemma_staged(q, of, of.stages@.len());
}

/// One in parentheses is covered where the pipeline in them is, and has no `sort`.
proof fn lemma_covers_in(q: Asked, of: Source, inner: Tabular)
    requires
        of.is == Primary::Of(inner) || of.is == Primary::Once(inner),
        covers_source(q, of),
    ensures
        covers_tabular(q, inner),
        !sorts(inner.stages@),
{
}

/// It gives what that pipeline gives.
proof fn lemma_tabled_in(q: Asked, of: Source, inner: Tabular)
    requires
        of.is == Primary::Of(inner) || of.is == Primary::Once(inner),
    ensures
        source(q, of) == tabled(q, inner),
{
}

/// So the walk makes of it what the meaning does.
proof fn lemma_source_in(q: Asked, of: Source, inner: Tabular)
    requires
        of.is == Primary::Of(inner) || of.is == Primary::Once(inner),
        covers_source(q, of),
    ensures
        covers_tabular(q, inner),
        source(q, of) == piped(q, inner),
{
    lemma_covers_in(q, of, inner);
    lemma_tabled_in(q, of, inner);
    lemma_piped(q, inner);
}

/// A pipeline that begins with one in parentheses.
proof fn lemma_begins_in(k: Kql, after: Kql, r: Table, of: Source, inner: Tabular)
    requires
        of.is == Primary::Of(inner) || of.is == Primary::Once(inner),
        walks_tabular(k, after, r, inner),
    ensures
        walks_source(k, after, r, of),
{
    assert forall|q: Asked, w: World|
        #![trigger knows(k, q), sees(q, w)]
        knows(k, q) && sees(q, w) && all_apart(k.s.named()) && covers_source(q, of) implies makes(
        k,
        after,
        r,
        q,
        source(q, of),
    ) by {
        lemma_source_in(q, of, inner);
    }
}

/// What the name of a table of a `let` gives.
proof fn lemma_source_let(q: Asked, of: Source, n: Name, one: Let, value: Tabular)
    requires
        of.is == Primary::Named(n),
        n.stands matches Stands::Let(it) && *it == one,
        one.of == Of::Table(value),
        covers_source(q, of),
    ensures
        q.lets.contains_key(one.at.start as int),
        q.lets[one.at.start as int] == value,
        !sorts(value.stages@),
        covers_tabular(unbound(q), value),
        source(q, of) == let_table(q, value),
{
    assert(source(q, of) == named_table(q, n));
}

/// A pipeline that begins with such a name.
proof fn lemma_begins_let(
    k: Kql,
    after: Kql,
    r: Table,
    of: Source,
    n: Name,
    one: Let,
    value: Tabular,
)
    requires
        of.is == Primary::Named(n),
        n.stands matches Stands::Let(it) && *it == one,
        one.of == Of::Table(value),
        walks_let_table(k, after, r, one, value),
    ensures
        walks_source(k, after, r, of),
{
    assert forall|q: Asked, w: World|
        #![trigger knows(k, q), sees(q, w)]
        knows(k, q) && sees(q, w) && all_apart(k.s.named()) && covers_source(q, of) implies makes(
        k,
        after,
        r,
        q,
        source(q, of),
    ) by {
        lemma_source_let(q, of, n, one, value);
    }
}

/// The `let` that a name stands for.
spec fn let_of(n: Name) -> Let {
    match n.stands {
        Stands::Let(one) => *one,
        _ => arbitrary(),
    }
}

/// A pipeline that begins with a table of a `let`, or with a pipeline in parentheses.
pub(in crate::kql) proof fn lemma_begins(k: Kql, after: Kql, r: Table, of: Source)
    requires
        match of.is {
            Primary::Named(n) => n.stands matches Stands::Let(one) && one.of matches Of::Table(
                value,
            ) && walks_let_table(k, after, r, *one, value),
            Primary::Of(inner) => walks_tabular(k, after, r, inner),
            Primary::Once(inner) => walks_tabular(k, after, r, inner),
            _ => false,
        },
    ensures
        walks_source(k, after, r, of),
{
    match of.is {
        Primary::Named(n) => {
            if let Stands::Let(one) = n.stands {
                if let Of::Table(value) = one.of {
                    lemma_begins_let(k, after, r, of, n, let_of(n), value);
                }
            }
        },
        Primary::Of(inner) => lemma_begins_in(k, after, r, of, inner),
        Primary::Once(inner) => lemma_begins_in(k, after, r, of, inner),
        _ => {},
    }
}

/// "Every `ref` reads that table": a plan's name gives what the plan does. It has the last
/// name that was given, and reads only those before it.
proof fn lemma_name_gives(
    j: formal::Json,
    r: formal::Json,
    name: Text,
    named: Seq<(Text, formal::Json)>,
    q: Asked,
    t: Tabled,
)
    requires
        gives(j, named, q, t),
        refers(r, name),
        t.beside is None,
    ensures
        gives(r, named.push((name, j)), q, t),
{
    reveal(gives);
    let more = named.push((name, j));
    assert forall|w: World, p: means_as::Plan, at: Scope|
        says_plan(r, p) && runs(q, w, more) && stood(t, at) implies #[trigger] gives_so(
        q,
        t,
        w,
        p,
        at,
    ) by {
        assert("plan"@ != "node"@) by {
            reveal_strlit("node");
            reveal_strlit("plan");
        }
        lemma_node(r, "ref"@, seq![("plan"@, formal::Json::Str(name))]);
        assert(seq![("plan"@, formal::Json::Str(name))][0].0 == "plan"@);
        lemma_ref_says(r, p);
        ref_is(w, p, at);
        assert(more[named.len() as int] == (name, j));
        let deeper = w.deeper();
        assert(runs(q, deeper, named)) by {
            assert forall|i: int| 0 <= i < named.len() implies deeper.module.plans.contains_key(
                (#[trigger] named[i]).0,
            ) && says_plan(named[i].1, deeper.module.plans[named[i].0]) by {
                assert(named[i] == more[i]);
            }
            super::frame::lemma_said(named, deeper);
        }
        assert(p matches means_as::Plan::Ref { plan } && plan == name);
        let there = if w.module.once.contains(name) {
            Scope::empty(Site { run: at.site.run, way: seq![Crumb::Plan(name)] })
        } else {
            Scope { site: at.site.at(Crumb::Plan(name)), ..at }
        };
        assert(bare(there));
        assert(gives_so(q, t, deeper, w.module.plans[name], there));
    }
}

pub(in crate::kql) proof fn lemma_gives_outside(
    j: formal::Json,
    named: Seq<(Text, formal::Json)>,
    q: Asked,
    t: Tabled,
    u: Tabled,
)
    requires
        u == (Tabled { given: u.given, ..t }),
    ensures
        gives(j, named, outside(q), t) == gives(j, named, q, u),
{
    assert(alike(outside(q), q));
    assert(t == (Tabled { given: t.given, ..u }));
    if gives(j, named, outside(q), t) {
        lemma_gives_alike(j, named, outside(q), q, t, u);
    }
    if gives(j, named, q, u) {
        lemma_gives_alike(j, named, q, outside(q), u, t);
    }
}

/// Whether two are asked alike of all that a plan's rows are held to.
pub(in crate::kql) open spec fn alike(q: Asked, p: Asked) -> bool {
    &&& p.env == q.env
    &&& p.own == q.own
    &&& p.now == q.now
    &&& p.events == q.events
    &&& p.names == q.names
}

/// What a plan gives to one it gives to the other.
proof fn lemma_gives_alike(
    j: formal::Json,
    named: Seq<(Text, formal::Json)>,
    q: Asked,
    p: Asked,
    t: Tabled,
    u: Tabled,
)
    requires
        alike(q, p),
        gives(j, named, q, t),
        u == (Tabled { given: u.given, ..t }),
    ensures
        gives(j, named, p, u),
{
    reveal(gives);
    assert forall|w: World, plan: means_as::Plan, at: Scope|
        says_plan(j, plan) && runs(p, w, named) && stood(u, at) implies #[trigger] gives_so(
        p,
        u,
        w,
        plan,
        at,
    ) by {
        super::frame::lemma_said(named, w);
        assert(runs(q, w, named));
        assert(gives_so(q, t, w, plan, at));
        if let Ok(rows) = table(w, plan, at) {
            let all = bare_rows(rows);
            assert forall|i: int| 0 <= i < all.len() implies fits_row(p, u, #[trigger] all[i]) by {
                assert(fits_row(q, t, all[i]));
            }
        }
    }
}

/// One plan more has a name that none had.
pub(in crate::kql) proof fn lemma_one_more_named(
    named: Seq<(Text, formal::Json)>,
    name: Text,
    j: formal::Json,
)
    requires
        all_apart(named),
        !is_named(named, name),
        name != "main"@,
    ensures
        all_apart(named.push((name, j))),
{
    let more = named.push((name, j));
    assert forall|i: int| 0 <= i < more.len() implies (#[trigger] more[i]).0 != "main"@ by {
        if i < named.len() {
            assert(more[i] == named[i]);
        }
    }
    assert forall|a: int, b: int| 0 <= a < b < more.len() implies (#[trigger] more[a]).0 != (
    #[trigger] more[b]).0 by {
        assert(more[a] == named[a]);
        if b < named.len() {
            assert(more[b] == named[b]);
        }
    }
}

/// A table gets a name for its plan, and is read by it.
pub(in crate::kql) proof fn lemma_table_named(
    k: Kql,
    before: Kql,
    was: Table,
    after: Kql,
    r: Table,
    name: Text,
    of: Tabular,
)
    requires
        walks_tabular(k, before, was, of),
        after.work == before.work,
        after.s.follows() == before.s.follows(),
        after.s.named() == before.s.named().push((name, was.plan.formal())),
        after.s.large().len() >= before.s.large().len(),
        after.s.large().len() == before.s.large().len() ==> !is_named(before.s.named(), name)
            && name != "main"@,
        refers(r.plan.formal(), name),
        r == (Table { plan: r.plan, split: r.split, ..was }),
        typed_split(was.split@) ==> typed_split(r.split@),
        reads_alike(before, after),
    ensures
        walks_tabular(k, after, r, of),
{
    assert forall|q: Asked, w: World|
        #![trigger knows(k, q), sees(q, w)]
        knows(k, q) && sees(q, w) && all_apart(k.s.named()) && covers_tabular(q, of) implies makes(
        k,
        after,
        r,
        q,
        piped(q, of),
    ) by {
        let t = piped(q, of);
        lemma_staged(q, of, of.stages@.len());
        assert(makes(k, before, was, q, t));
        if after.s.large().len() == k.s.large().len() {
            assert(works(before, was, q, t));
            if after.work < super::MOST_WORK {
                assert(had_room(k, before));
                lemma_named_at_work(before, was, after, r, name, q, t);
            }
        }
    }
}

/// What a table was at work with, it is once its plan has a name, and it is read by that.
proof fn lemma_named_at_work(
    before: Kql,
    was: Table,
    after: Kql,
    r: Table,
    name: Text,
    q: Asked,
    t: Tabled,
)
    requires
        at_work(before, was, q, t),
        t.beside is None,
        gives(was.plan.formal(), before.s.named(), q, t),
        after.s.follows() == before.s.follows(),
        after.s.named() == before.s.named().push((name, was.plan.formal())),
        !is_named(before.s.named(), name),
        name != "main"@,
        refers(r.plan.formal(), name),
        r == (Table { plan: r.plan, split: r.split, ..was }),
        typed_split(was.split@) ==> typed_split(r.split@),
        reads_alike(before, after),
    ensures
        at_work(after, r, q, t),
        stands(after, r, q, t),
{
    lemma_one_more_named(before.s.named(), name, was.plan.formal());
    lemma_knows_on(before, after, q);
    super::frame::lemma_given_always_later(
        before.given@,
        t.given,
        q,
        before.s.named(),
        after.s.named(),
    );
    lemma_name_gives(was.plan.formal(), r.plan.formal(), name, before.s.named(), q, t);
}

/// The table of a `let` is its pipeline, asked outside of every row. It is kept for the places
/// that read it after this one, which have the same rows by any `ref` of its name.
pub(in crate::kql) proof fn lemma_let_table(
    k: Kql,
    begun: Kql,
    mid: Kql,
    first: Table,
    done: Kql,
    after: Kql,
    r: Table,
    name: Text,
    one: Let,
    of: Tabular,
    kept: (usize, Made),
)
    requires
        walks_tabular(begun, mid, first, of),
        walks_tabular(begun, done, r, of),
        reads_alike(k, begun),
        begun.work >= k.work,
        begun.s.follows() == k.s.follows(),
        begun.s.named() == k.s.named(),
        begun.s.large().len() == k.s.large().len(),
        done.work == mid.work,
        done.s.named() == mid.s.named().push((name, first.plan.formal())),
        done.s.large().len() >= mid.s.large().len(),
        after == (Kql { made: after.made, ..done }),
        after.made@ == done.made@.push(kept),
        kept.0 == one.at.start,
        is_made_of(kept.1, name, r),
    ensures
        walks_let_table(k, after, r, one, of),
{
    // The names kept for a `union` are carried as they are.
    hide(typed_split);
    assert forall|q: Asked, w: World|
        #![trigger knows(k, q), sees(q, w)]
        knows(k, q) && sees(q, w) && all_apart(k.s.named()) && q.lets.contains_key(
            one.at.start as int,
        ) && q.lets[one.at.start as int] == of && !sorts(of.stages@) && covers_tabular(
            unbound(q),
            of,
        ) implies makes(k, after, r, q, let_table(q, of)) by {
        let (o, t, u) = (unbound(q), tabled(unbound(q), of), let_table(q, of));
        lemma_knows_on(k, begun, q);
        lemma_remembers_alike(begun.s.named(), begun.made@, q, o);
        assert(given_everywhere(begun.given@, o.given, o, begun.s.named())) by {
            lemma_nothing_given(begun.given@, o, begun.s.named());
        }
        assert(knows(begun, o));
        assert(sees(o, w));
        lemma_staged(o, of, of.stages@.len());
        assert(makes(begun, done, r, o, t));
        assert(makes(begun, mid, first, o, t));
        if after.s.large().len() == k.s.large().len() && after.work < super::MOST_WORK {
            let named = done.s.named();
            assert(had_room(begun, done) && had_room(begun, mid));
            assert(at_work(done, r, o, t));
            assert forall|j: formal::Json| #[trigger] refers(j, name) implies gives(
                j,
                named,
                q,
                u,
            ) by {
                lemma_name_gives(first.plan.formal(), j, name, mid.s.named(), o, t);
                lemma_gives_alike(j, named, o, q, t, u);
            }
            lemma_remembers_alike(named, done.made@, q, o);
            assert(is_kept_so(named, q, kept));
            lemma_remembers_one(named, done.made@, q, kept);
            assert(extends(k.s.named(), named));
            super::frame::lemma_given_always_later(k.given@, q.given, q, k.s.named(), named);
            assert(knows(after, q));
            lemma_gives_alike(r.plan.formal(), named, o, q, t, u);
        }
    }
}

/// Whether what is kept of a table is that table, by the name that its plan has.
pub(in crate::kql) open spec fn is_made_of(made: Made, name: Text, of: Table) -> bool {
    &&& made.plan@ == name
    &&& known(made.columns@) == known(of.columns@)
    &&& made.open == of.open
    &&& of.order@.len() == 0 ==> made.order@.len() == 0
    &&& typed_split(of.split@) ==> typed_split(made.split@)
    &&& of.copies.keeps_none() ==> made.copies.keeps_none()
}

/// One table more is remembered.
proof fn lemma_remembers_one(
    named: Seq<(Text, formal::Json)>,
    made: Seq<(usize, Made)>,
    q: Asked,
    one: (usize, Made),
)
    requires
        remembers(named, made, q),
        is_kept_so(named, q, one),
    ensures
        remembers(named, made.push(one), q),
{
    reveal(remembers);
    let more = made.push(one);
    assert forall|i: int| 0 <= i < more.len() implies is_kept_so(named, q, #[trigger] more[i]) by {
        if i < made.len() {
            assert(more[i] == made[i]);
        }
    }
}

/// A table of a `let` that was made before is what the `let` stands for.
pub(in crate::kql) proof fn lemma_read_again(k: Kql, after: Kql, r: Table, one: Let, of: Tabular)
    requires
        goes_on(k, after),
        is_again(k.made@, one, r),
    ensures
        walks_let_table(k, after, r, one, of),
{
    assert forall|q: Asked, w: World|
        #![trigger knows(k, q), sees(q, w)]
        knows(k, q) && sees(q, w) && all_apart(k.s.named()) && q.lets.contains_key(
            one.at.start as int,
        ) && q.lets[one.at.start as int] == of && !sorts(of.stages@) && covers_tabular(
            unbound(q),
            of,
        ) implies makes(k, after, r, q, let_table(q, of)) by {
        lemma_knows_on(k, after, q);
        reveal(remembers);
        let i = choose|i: int|
            0 <= i < k.made@.len() && (#[trigger] k.made@[i]).0 == one.at.start && refers(
                r.plan.formal(),
                k.made@[i].1.plan@,
            ) && is_made_of(k.made@[i].1, k.made@[i].1.plan@, r) && reads_made(k.made@[i].1, r);
        lemma_remembers_on(k.s.named(), after.s.named(), k.made@, q);
        assert(is_kept_so(after.s.named(), q, k.made@[i]));
    }
}

/// Whether a table has nothing that what is kept of it lacks.
pub(in crate::kql) open spec fn reads_made(made: Made, r: Table) -> bool {
    &&& made.order@.len() == 0 ==> r.order@.len() == 0
    &&& typed_split(made.split@) ==> typed_split(r.split@)
    &&& made.copies.keeps_none() ==> r.copies.keeps_none()
}

/// Whether a table is read by the name of one that was made for a `let`.
pub(in crate::kql) open spec fn is_again(made: Seq<(usize, Made)>, one: Let, r: Table) -> bool {
    exists|i: int|
        0 <= i < made.len() && (#[trigger] made[i]).0 == one.at.start && refers(
            r.plan.formal(),
            made[i].1.plan@,
        ) && is_made_of(made[i].1, made[i].1.plan@, r) && reads_made(made[i].1, r)
}

/// The stages of a pipeline after its table.
pub(in crate::kql) proof fn lemma_pipeline(
    k: Kql,
    mid: Kql,
    first: Table,
    after: Kql,
    r: Table,
    of: Tabular,
)
    requires
        walks_source(k, mid, first, *of.source),
        walks_stages(k.ordered, mid, first, after, r, of.stages@),
        after.s.large().len() >= mid.s.large().len(),
    ensures
        walks_tabular(k, after, r, of),
{
    assert forall|q: Asked, w: World|
        #![trigger knows(k, q), sees(q, w)]
        knows(k, q) && sees(q, w) && all_apart(k.s.named()) && covers_tabular(q, of) implies makes(
        k,
        after,
        r,
        q,
        piped(q, of),
    ) by {
        let t = source(q, *of.source);
        lemma_staged(q, of, 0);
        assert(after_stages(q, t, of.stages@, 0) == t);
        assert(makes(k, mid, first, q, t));
        if mid.s.large().len() == k.s.large().len() {
            assert(super::staged::carries(
                mid,
                first,
                after,
                r,
                q,
                t,
                after_stages(q, t, of.stages@, of.stages@.len()),
            ));
        }
    }
}

/// The types of the items of a stage are asked of its columns and not of its rows.
proof fn lemma_same_types(q: Asked, was: Tabled, before: Tabled, stage: Stage, n: nat)
    requires
        on_row(q, was, Seq::empty()) == on_row(q, before, Seq::empty()),
    ensures
        item_types(q, was, stage, n) == item_types(q, before, stage, n),
    decreases n,
{
    if n > 0 {
        lemma_same_types(q, was, before, stage, (n - 1) as nat);
    }
}

/// The same of a `summarize`.
#[verifier::spinoff_prover]
proof fn lemma_same_summary(q: Asked, was: Tabled, before: Tabled, stage: Stage)
    requires
        stage.is is Summarize,
        was.columns == before.columns,
        was.open == before.open,
        was.stored == before.stored,
        was.given == before.given,
        covers_stage(q, before, stage),
    ensures
        ({
            let (is, made) = (shape_step(q, was, stage), after_stage(q, before, stage));
            is.columns == made.columns && is.open == made.open && is.stored == made.stored
                && is.given == made.given
        }),
{
    hide(after_stage);
    hide(shape_step);
    if let Does::Summarize(aggs, keys) = stage.is {
        if super::around::taken::takes_around(keys@, aggs@) {
            super::around::walked::lemma_same_around(q, was, before, stage);
        } else if super::grouped::tells_groups(keys@, aggs@) {
            super::grouped::lemma_same_groups(q, was, before, stage);
        } else if super::picked::picks_rows(keys@, aggs@) {
            super::picked::lemma_same_picked(q, was, before, stage);
        } else if super::picked::alone::picks_alone(keys@, aggs@) {
            super::picked::alone::lemma_same_alone(q, was, before, stage);
        } else {
            super::picked::beside::lemma_same_beside(q, was, before, stage);
        }
    }
}

/// The same of an `extend`.
#[verifier::spinoff_prover]
proof fn lemma_same_extend(q: Asked, was: Tabled, before: Tabled, stage: Stage)
    requires
        stage.is is Extend,
        was.columns == before.columns,
        was.open == before.open,
        was.stored == before.stored,
        was.given == before.given,
    ensures
        ({
            let (is, made) = (shape_step(q, was, stage), after_stage(q, before, stage));
            is.columns == made.columns && is.open == made.open && is.stored == made.stored
                && is.given == made.given
        }),
{
    lemma_same_types(q, was, before, stage, items_of(stage).len());
}

/// What a stage makes has the columns of its shape.
#[verifier::spinoff_prover]
proof fn lemma_same_shape(q: Asked, was: Tabled, before: Tabled, stage: Stage)
    requires
        was.columns == before.columns,
        was.open == before.open,
        was.stored == before.stored,
        was.given == before.given,
        covers_stage(q, before, stage),
    ensures
        ({
            let (is, made) = (shape_step(q, was, stage), after_stage(q, before, stage));
            is.columns == made.columns && is.open == made.open && is.stored == made.stored
                && is.given == made.given
        }),
    decreases stage, 1nat,
{
    hide(shape_step);
    hide(after_stage);
    match stage.is {
        Does::Union(u) => {
            lemma_leg_shapes(outside(q), u);
            lemma_union_step(q, was, before, stage);
        },
        Does::Join(j) => {
            lemma_right_shape(outside(q), j);
            lemma_join_step(q, was, before, stage);
        },
        Does::Extend(_) => lemma_same_extend(q, was, before, stage),
        Does::Project(_) => {
            lemma_same_project(q, was, before, stage);
        },
        Does::Fewer(..) => lemma_same_fewer(q, was, before, stage),
        Does::Reorder(..) => lemma_same_reorder(q, was, before, stage),
        Does::Rename(_) => lemma_same_rename(q, was, before, stage),
        Does::Parse(_) => lemma_same_parse(q, was, before, stage),
        Does::ParseKv(_) => lemma_same_keyed(q, was, before, stage),
        Does::Count(_) => lemma_same_count(q, was, before, stage),
        Does::Distinct(star, items) => {
            super::distinct::lemma_same_distinct(q, was, before, stage, star, items@);
        },
        Does::Summarize(..) => {
            lemma_same_summary(q, was, before, stage);
        },
        Does::Expand(x) => super::spread::lemma_same_expand(q, was, before, stage, x),
        Does::Search(..) => lemma_same_searched(q, was, before, stage),
        Does::Apply(..) => {
            if super::applied_plan::covers_applied(q, before, stage) {
                super::applied_plan::lemma_apply_same(q, was, before, stage);
            } else {
                super::anew::shaped::lemma_anew_same(q, was, before, stage);
            }
        },
        _ => lemma_same_others(q, was, before, stage),
    }
}

/// The same of an `extend` that is covered over some other table.
#[verifier::spinoff_prover]
proof fn lemma_kind_extend(q: Asked, was: Tabled, before: Tabled, some: Tabled, stage: Stage)
    requires
        same_columns(was, before),
        stage.is is Extend,
        covers_stage(q, some, stage),
    ensures
        same_columns(shape_step(q, was, stage), after_stage(q, before, stage)),
{
    lemma_same_extend(q, was, before, stage);
}

/// The same of a `summarize` that is covered over some other table.
#[verifier::spinoff_prover]
proof fn lemma_kind_summary(q: Asked, was: Tabled, before: Tabled, some: Tabled, stage: Stage)
    requires
        same_columns(was, before),
        stage.is is Summarize,
        covers_stage(q, some, stage),
    ensures
        same_columns(shape_step(q, was, stage), after_stage(q, before, stage)),
{
    let (keys, aggs) = (
        super::meaning::tables::grouped::keys_of(stage),
        super::meaning::tables::grouped::aggregates_of(stage),
    );
    if super::around::taken::takes_around(keys, aggs) {
        super::around::walked::lemma_same_around(q, was, before, stage);
    } else if super::grouped::tells_groups(keys, aggs) {
        super::grouped::lemma_same_groups(q, was, before, stage);
    } else {
        lemma_kind_picked(q, was, before, stage);
    }
}

/// The same of one that picks rows.
#[verifier::spinoff_prover]
proof fn lemma_kind_picked(q: Asked, was: Tabled, before: Tabled, stage: Stage)
    requires
        same_columns(was, before),
        stage.is is Summarize,
        ({
            let (keys, aggs) = (
                super::meaning::tables::grouped::keys_of(stage),
                super::meaning::tables::grouped::aggregates_of(stage),
            );
            super::picked::picks_rows(keys, aggs) || super::picked::alone::picks_alone(keys, aggs)
                || super::picked::beside::picks_beside(keys, aggs)
        }),
    ensures
        same_columns(shape_step(q, was, stage), after_stage(q, before, stage)),
{
    hide(after_stage);
    hide(shape_step);
    let keys = super::meaning::tables::grouped::keys_of(stage);
    assert(super::meaning::tables::grouped::keyed_plainly(stage)) by {
        assert forall|j: int| 0 <= j < keys.len() implies !((
        #[trigger] keys[j]).gives is Several) by {
            assert(super::picked::key_column(keys[j]) is Some);
        }
    }
    super::picked::beside::lemma_same_summary(q, was, before, stage);
}

/// The same of a stage of an `mv-apply` that makes its rows anew, which is covered over some
/// other table: of the stage itself that says enough.
#[verifier::spinoff_prover]
pub(in crate::kql) proof fn lemma_kind_shape(
    q: Asked,
    was: Tabled,
    before: Tabled,
    some: Tabled,
    stage: Stage,
)
    requires
        same_columns(was, before),
        super::anew::covered::is_kind(stage),
        covers_stage(q, some, stage),
    ensures
        same_columns(shape_step(q, was, stage), after_stage(q, before, stage)),
{
    hide(after_stage);
    hide(shape_step);
    match stage.is {
        Does::Extend(_) => lemma_kind_extend(q, was, before, some, stage),
        Does::Project(_) => lemma_same_project(q, was, before, stage),
        Does::Count(_) => lemma_same_count(q, was, before, stage),
        Does::Summarize(..) => lemma_kind_summary(q, was, before, some, stage),
        _ => lemma_same_others(q, was, before, stage),
    }
}

/// The same of a `search` where nobody reads `$table`.
#[verifier::spinoff_prover]
proof fn lemma_same_searched(q: Asked, was: Tabled, before: Tabled, stage: Stage)
    requires
        stage.is is Search,
        !tags(q),
        was.columns == before.columns,
        was.open == before.open,
        was.stored == before.stored,
        was.given == before.given,
    ensures
        ({
            let (is, made) = (shape_step(q, was, stage), after_stage(q, before, stage));
            is.columns == made.columns && is.open == made.open && is.stored == made.stored
                && is.given == made.given
        }),
{
}

/// Such a `search` does not say which table its rows are of.
proof fn lemma_untagged(
    q: Asked,
    before: Tabled,
    stage: Stage,
    one: Option<Text>,
    other: Option<Text>,
)
    requires
        stage.is is Search,
        !tags(q),
    ensures
        searched(q, before, stage, one) == searched(q, before, stage, other),
{
}

/// The same of the stages that change no column.
#[verifier::spinoff_prover]
proof fn lemma_same_others(q: Asked, was: Tabled, before: Tabled, stage: Stage)
    requires
        stage.is is Where || stage.is is Serialize || stage.is is Render || stage.is is Take
            || stage.is is Top || stage.is is Sort || (stage.is matches Does::As(_, number)
            && number is None),
        was.columns == before.columns,
        was.open == before.open,
        was.stored == before.stored,
        was.given == before.given,
    ensures
        ({
            let (is, made) = (shape_step(q, was, stage), after_stage(q, before, stage));
            is.columns == made.columns && is.open == made.open && is.stored == made.stored
                && is.given == made.given
        }),
{
}

/// The same of a `count`.
#[verifier::spinoff_prover]
proof fn lemma_same_count(q: Asked, was: Tabled, before: Tabled, stage: Stage)
    requires
        stage.is is Count,
        was.columns == before.columns,
        was.open == before.open,
        was.stored == before.stored,
        was.given == before.given,
    ensures
        ({
            let (is, made) = (shape_step(q, was, stage), after_stage(q, before, stage));
            is.columns == made.columns && is.open == made.open && is.stored == made.stored
                && is.given == made.given
        }),
{
}

/// The same of a `project-away` and a `project-keep`.
#[verifier::spinoff_prover]
proof fn lemma_same_fewer(q: Asked, was: Tabled, before: Tabled, stage: Stage)
    requires
        stage.is is Fewer,
        covers_stage(q, before, stage),
        was.columns == before.columns,
        was.open == before.open,
        was.stored == before.stored,
        was.given == before.given,
    ensures
        ({
            let (is, made) = (shape_step(q, was, stage), after_stage(q, before, stage));
            is.columns == made.columns && is.open == made.open && is.stored == made.stored
                && is.given == made.given
        }),
{
}

/// The same of a `project-reorder`.
#[verifier::spinoff_prover]
proof fn lemma_same_reorder(q: Asked, was: Tabled, before: Tabled, stage: Stage)
    requires
        stage.is is Reorder,
        was.columns == before.columns,
        was.open == before.open,
        was.stored == before.stored,
        was.given == before.given,
    ensures
        ({
            let (is, made) = (shape_step(q, was, stage), after_stage(q, before, stage));
            is.columns == made.columns && is.open == made.open && is.stored == made.stored
                && is.given == made.given
        }),
{
}

/// The same of a `project-rename`.
#[verifier::spinoff_prover]
proof fn lemma_same_rename(q: Asked, was: Tabled, before: Tabled, stage: Stage)
    requires
        stage.is is Rename,
        covers_stage(q, before, stage),
        was.columns == before.columns,
        was.open == before.open,
        was.stored == before.stored,
        was.given == before.given,
    ensures
        ({
            let (is, made) = (shape_step(q, was, stage), after_stage(q, before, stage));
            is.columns == made.columns && is.open == made.open && is.stored == made.stored
                && is.given == made.given
        }),
{
}

/// The same of a `parse`.
#[verifier::spinoff_prover]
proof fn lemma_same_parse(q: Asked, was: Tabled, before: Tabled, stage: Stage)
    requires
        stage.is is Parse,
        covers_stage(q, before, stage),
        was.columns == before.columns,
        was.open == before.open,
        was.stored == before.stored,
        was.given == before.given,
    ensures
        ({
            let (is, made) = (shape_step(q, was, stage), after_stage(q, before, stage));
            is.columns == made.columns && is.open == made.open && is.stored == made.stored
                && is.given == made.given
        }),
{
}

/// The same of a `parse-kv`.
proof fn lemma_same_keyed(q: Asked, was: Tabled, before: Tabled, stage: Stage)
    requires
        stage.is is ParseKv,
        was.columns == before.columns,
        was.open == before.open,
        was.stored == before.stored,
        was.given == before.given,
    ensures
        ({
            let (is, made) = (shape_step(q, was, stage), after_stage(q, before, stage));
            is.columns == made.columns && is.open == made.open && is.stored == made.stored
                && is.given == made.given
        }),
{
}

/// The same of a `project`.
proof fn lemma_same_project(q: Asked, was: Tabled, before: Tabled, stage: Stage)
    requires
        stage.is is Project,
        was.columns == before.columns,
        was.open == before.open,
        was.stored == before.stored,
        was.given == before.given,
        all_own(items_of(stage)),
    ensures
        ({
            let (is, made) = (shape_step(q, was, stage), after_stage(q, before, stage));
            is.columns == made.columns && is.open == made.open && is.stored == made.stored
                && is.given == made.given
        }),
{
    lemma_same_types(q, was, before, stage, items_of(stage).len());
    lemma_made_columns(q, before, stage);
}

/// Whether two tables are of the same columns.
pub(in crate::kql) open spec fn same_columns(a: Tabled, b: Tabled) -> bool {
    a.columns == b.columns && a.open == b.open && a.stored == b.stored && a.given == b.given
}

/// A pipeline that begins with a `let` of a table is covered where the pipeline of the `let`
/// and its own stages are.
proof fn check_a_let_is_covered(q: Asked, of: Source, value: Tabular)
    requires
        of.is matches Primary::Named(name) && name.stands matches Stands::Let(one) && one.of
            == Of::Table(value) && q.lets.contains_key(one.at.start as int)
            && q.lets[one.at.start as int] == value,
        !sorts(value.stages@),
        covers_tabular(unbound(q), value),
    ensures
        covers_source(q, of),
        source(q, of).may == tabled(unbound(q), value).may,
{
    reveal_with_fuel(covers_source, 2);
}

/// A custom table with no column in the catalogue is covered, and a column of it whose name ends
/// with `_s` is a text.
proof fn check_a_custom_table_is_covered(q: Asked, of: Source, name: Text)
    requires
        of.is matches Primary::Named(n) && n.stands is Nothing && n.text@ == name,
        is_plain_name(name),
        (q.catalog)(name) is None,
        (q.listed)(name) == Some(Seq::<(Text, Type)>::empty()),
        fits_table(q, name, workspace_columns(q, name)->0),
        q.names == set!["Host_s"@],
        q.spelled == seq!["Host_s"@],
    ensures
        covers_source(q, of),
        source(q, of).open,
        source(q, of).columns == seq![("Host_s"@, Type::Str)],
{
    reveal_strlit("Host_s");
    reveal_strlit("Timestamp");
    reveal_strlit("TimeGenerated");
    reveal_strlit("Type");
    assert("Host_s"@.len() == 6 && "Timestamp"@.len() == 9 && "TimeGenerated"@.len() == 13
        && "Type"@.len() == 4);
    let none = Seq::<(Text, Type)>::empty();
    reveal_with_fuel(with_suffixed, 2);
    assert(with_suffixed(q.spelled, none, 1) =~= seq![("Host_s"@, Type::Str)]);
    assert(doubled("Host_s"@) == "Host_s"@);
}

/// The columns of the legs of a `union` are asked of their shapes.
pub(in crate::kql) proof fn lemma_leg_shapes(q: Asked, u: Union)
    requires
        forall|k: int| 0 <= k < u.legs@.len() ==> covers_source(q, (#[trigger] u.legs@[k]).of),
    ensures
        forall|k: int|
            0 <= k < u.legs@.len() ==> same_columns(
                tables::shapes::shape_source(q, (#[trigger] u.legs@[k]).of),
                source(q, u.legs@[k].of),
            ),
    decreases u, 0nat,
{
    assert forall|k: int| 0 <= k < u.legs@.len() implies same_columns(
        tables::shapes::shape_source(q, (#[trigger] u.legs@[k]).of),
        source(q, u.legs@[k].of),
    ) by {
        lemma_source_shape(q, u.legs@[k].of);
    }
}

/// So are those of the right side of a `join`.
pub(in crate::kql) proof fn lemma_right_shape(q: Asked, j: Join)
    requires
        j.right matches Some(right) && covers_source(q, right),
    ensures
        same_columns(tables::shapes::shape_source(q, j.right->0), source(q, j.right->0)),
    decreases j, 0nat,
{
    if let Some(right) = j.right {
        lemma_source_shape(q, right);
    }
}

/// The columns of a name of rows are asked of its shape, where those of its pipeline are.
proof fn lemma_name_shape(q: Asked, name: Name)
    requires
        match name.stands {
            Stands::Nothing => true,
            Stands::Let(one) => one.of matches Of::Table(value) && same_columns(
                tables::shapes::shape(let_asks(q, one.at.start as int, value), value),
                tabled(let_asks(q, one.at.start as int, value), value),
            ),
            _ => false,
        },
    ensures
        same_columns(tables::shapes::shape_named(q, name), named_table(q, name)),
{
}

/// The columns of what a pipeline begins with are asked of its shape.
proof fn lemma_source_shape(q: Asked, of: Source)
    requires
        covers_source(q, of),
    ensures
        same_columns(tables::shapes::shape_source(q, of), source(q, of)),
    decreases of, 0nat,
{
    match of.is {
        Primary::Named(name) => {
            if let Stands::Let(one) = name.stands {
                if let Of::Table(value) = one.of {
                    lemma_pipeline_shape(unbound(q), value);
                    assert(let_asks(q, one.at.start as int, value) == unbound(q));
                }
            }
            lemma_name_shape(q, name);
            assert(source(q, of) == named_table(q, name));
            assert(tables::shapes::shape_source(q, of) == tables::shapes::shape_named(q, name));
        },
        Primary::Of(inner) => {
            lemma_pipeline_shape(q, inner);
            assert(source(q, of) == tabled(q, inner));
            assert(tables::shapes::shape_source(q, of) == tables::shapes::shape(q, inner));
        },
        Primary::Once(inner) => {
            lemma_pipeline_shape(q, inner);
            assert(source(q, of) == tabled(q, inner));
            assert(tables::shapes::shape_source(q, of) == tables::shapes::shape(q, inner));
        },
        Primary::Union(u) => {
            lemma_leg_shapes(q, u);
            lemma_union_begins(q, of);
        },
        Primary::Print(items) => {
            lemma_print_shape(q, of, items@);
        },
        Primary::Call(e) => lemma_call_shape(q, of, *e),
        Primary::Points(..) => lemma_range_shape(q, of),
        _ => {},
    }
}

/// The same of a pipeline.
proof fn lemma_pipeline_shape(q: Asked, of: Tabular)
    requires
        covers_tabular(q, of),
    ensures
        same_columns(tables::shapes::shape(q, of), tabled(q, of)),
    decreases of, of.stages@.len() + 1, 0nat,
{
    lemma_staged(q, of, of.stages@.len());
}

/// Whether each outcome of the first is one of the second, in some order. Opaque: of rows that
/// blend with themselves the solver would ask that without end.
#[verifier::opaque]
spec fn keeps_to(has: Rows, may: Rows) -> bool {
    blends(has, may)
}

/// Whether one of the first `n` stages is a `sort`.
spec fn sorts_first(of: Seq<Stage>, n: nat) -> bool {
    exists|i: int| 0 <= i < n && (#[trigger] of[i]).is is Sort
}

// Of a pipeline's stages the lemmas below say what one more is by these names, each opaque: a
// stage is one of thirty, and the solver would unfold every one of them for each table.
/// What the meaning has of the first `n` stages.
#[verifier::opaque]
spec fn may_at(q: Asked, of: Tabular, n: nat) -> Tabled {
    staged(q, of, n)
}

/// Its shape.
#[verifier::opaque]
spec fn shape_at(q: Asked, of: Tabular, n: nat) -> Tabled {
    tables::shapes::shape_staged(q, of, n)
}

/// What the walk makes of them.
#[verifier::opaque]
spec fn has_at(q: Asked, of: Tabular, n: nat) -> Tabled {
    after_stages(q, source(q, *of.source), of.stages@, n)
}

/// What the meaning has of a stage.
#[verifier::opaque]
spec fn may_step(q: Asked, t: Tabled, of: Stage) -> Tabled {
    step(q, t, of)
}

/// Its shape.
#[verifier::opaque]
spec fn shape_of_step(q: Asked, t: Tabled, of: Stage) -> Tabled {
    tables::shapes::shape_step(q, t, of)
}

/// What the walk makes of it.
#[verifier::opaque]
spec fn has_step(q: Asked, t: Tabled, of: Stage) -> Tabled {
    after_stage(q, t, of)
}

/// Whether it is covered, and keeps to any order of the rows after a `sort`.
#[verifier::opaque]
spec fn is_right(q: Asked, t: Tabled, of: Stage, sorted: bool) -> bool {
    covers_stage(q, t, of) && (sorted ==> commutes(q, t, of))
}

/// The columns of a table, of the rows of another.
spec fn of_shape(shape: Tabled, t: Tabled) -> Tabled {
    Tabled { columns: shape.columns, open: shape.open, stored: shape.stored, beside: None, ..t }
}

/// One stage more, a `sort` or one after it.
proof fn lemma_stage_sorted(
    q: Asked,
    was: Tabled,
    before: Tabled,
    allowed: Tabled,
    stage: Stage,
    sorted: bool,
)
    requires
        is_right(q, before, stage, sorted),
        before.beside is None,
        before == (Tabled { may: before.may, ..allowed }),
        keeps_to(before.may, allowed.may),
        same_columns(was, allowed),
        !sorted ==> allowed == before,
        sorted || stage.is is Sort,
    ensures
        ({
            let is = shape_of_step(q, was, stage);
            let made = has_step(q, before, stage);
            let next = of_shape(is, may_step(q, allowed, stage));
            &&& made == (Tabled { may: made.may, ..next })
            &&& keeps_to(made.may, next.may)
            &&& !sorted && !(stage.is is Sort) ==> next == made
            &&& is.given == next.given
            &&& made.beside is None
        }),
    decreases stage, 2nat, 0nat,
{
    reveal(keeps_to);
    reveal(is_right);
    reveal(may_step);
    reveal(shape_of_step);
    reveal(has_step);
    let made = after_stage(q, before, stage);
    lemma_same_shape(q, was, before, stage);
    lemma_stage_beside(q, before, stage);
    lemma_along(q, before, allowed, stage);
}

/// One stage more, where none is a `sort`.
proof fn lemma_stage_plain(
    q: Asked,
    was: Tabled,
    before: Tabled,
    allowed: Tabled,
    stage: Stage,
    sorted: bool,
)
    requires
        is_right(q, before, stage, sorted),
        before.beside is None,
        before == (Tabled { may: before.may, ..allowed }),
        keeps_to(before.may, allowed.may),
        same_columns(was, allowed),
        !sorted ==> allowed == before,
        !sorted && !(stage.is is Sort),
    ensures
        ({
            let is = shape_of_step(q, was, stage);
            let made = has_step(q, before, stage);
            let next = of_shape(is, may_step(q, allowed, stage));
            &&& made == (Tabled { may: made.may, ..next })
            &&& keeps_to(made.may, next.may)
            &&& !sorted && !(stage.is is Sort) ==> next == made
            &&& is.given == next.given
            &&& made.beside is None
        }),
    decreases stage, 2nat, 0nat,
{
    reveal(keeps_to);
    reveal(is_right);
    reveal(may_step);
    reveal(shape_of_step);
    reveal(has_step);
    let made = after_stage(q, before, stage);
    lemma_same_shape(q, was, before, stage);
    lemma_stage_beside(q, before, stage);
    lemma_blends_itself(made.may);
}

/// A `search` is covered only where nobody writes `$table`.
proof fn lemma_search_untagged(q: Asked, t: Tabled, stage: Stage, sorted: bool)
    requires
        is_right(q, t, stage, sorted),
        stage.is is Search,
    ensures
        !tags(q),
{
    reveal(is_right);
}

/// One stage more, after ones of which some are a `sort` or none is.
proof fn lemma_stage_more(
    q: Asked,
    was: Tabled,
    before: Tabled,
    allowed: Tabled,
    stage: Stage,
    sorted: bool,
)
    requires
        is_right(q, before, stage, sorted),
        before.beside is None,
        before == (Tabled { may: before.may, ..allowed }),
        keeps_to(before.may, allowed.may),
        same_columns(was, allowed),
        !sorted ==> allowed == before,
    ensures
        ({
            let is = shape_of_step(q, was, stage);
            let made = has_step(q, before, stage);
            let next = of_shape(is, may_step(q, allowed, stage));
            &&& made == (Tabled { may: made.may, ..next })
            &&& keeps_to(made.may, next.may)
            &&& !sorted && !(stage.is is Sort) ==> next == made
            &&& is.given == next.given
            &&& made.beside is None
        }),
        stage.is is Search ==> !tags(q),
    decreases stage, 2nat, 1nat,
{
    if sorted || stage.is is Sort {
        lemma_stage_sorted(q, was, before, allowed, stage, sorted);
    } else {
        lemma_stage_plain(q, was, before, allowed, stage, sorted);
    }
    if stage.is is Search {
        lemma_search_untagged(q, before, stage, sorted);
    }
}

/// A pipeline has no parameters beside its table.
pub(in crate::kql) proof fn lemma_tabled_beside(q: Asked, of: Tabular)
    ensures
        tabled(q, of).beside is None,
{
    reveal_with_fuel(staged, 1);
}

/// The items of a `print` leave what is beside its one row.
proof fn lemma_prints_beside(q: Asked, of: Source, start: Tabled, n: nat)
    ensures
        tables::prints(q, of, start, n).beside == start.beside,
    decreases n,
{
    reveal_with_fuel(tables::prints, 2);
    if n > 0 {
        lemma_prints_beside(q, of, start, (n - 1) as nat);
    }
}

/// A table that the query names has no parameters beside it.
proof fn lemma_named_beside(q: Asked, n: Name)
    requires
        !(n.stands is Given),
    ensures
        named_table(q, n).beside is None,
{
    hide(tabled);
    if let Stands::Let(l) = n.stands {
        match l.of {
            Of::Table(t) => {
                lemma_tabled_beside(tables::let_asks(q, l.at.start as int, t), t);
            },
            Of::Function(f) => {
                if let Body::Table(t) = f.body {
                    lemma_tabled_beside(outside(q), t);
                }
            },
            _ => {},
        }
    }
}

/// Nor has one that a function of the query gives.
proof fn lemma_called_beside(q: Asked, e: Expr)
    ensures
        tables::called_table(q, e).beside is None,
{
    hide(tabled);
    if let Says::Call(c) = e.says {
        if let Stands::Let(l) = c.stands {
            if let Of::Function(f) = l.of {
                if let Body::Table(t) = f.body {
                    lemma_tabled_beside(
                        Asked {
                            given: super::meaning::bound_call(outside(q), c, f.takes@.len(), 0),
                            ..outside(q)
                        },
                        t,
                    );
                }
            }
        }
    }
}

/// Nor has the row of a `print`.
proof fn lemma_printed_beside(q: Asked, of: Source)
    ensures
        tables::printed(q, of).beside is None,
{
    if let Primary::Print(items) = of.is {
        let start = Tabled {
            columns: Seq::empty(),
            open: false,
            stored: Map::empty(),
            may: tables::rows::exactly(Ok(seq![Seq::empty()])),
            given: q.given,
            untold: false,
            sorted: false,
            beside: None,
        };
        let made = tables::prints(q, of, start, items@.len());
        lemma_prints_beside(q, of, start, items@.len());
        reveal_with_fuel(tables::prints, 2);
        reveal_with_fuel(tables::printed, 2);
        assert(tables::printed(q, of) == if tables::stands_twice(items@) {
            tables::rows::refused_table(made)
        } else {
            made
        });
    }
}

/// Nor have the rows of a `union`, of a `datatable` and of a `range`.
proof fn lemma_made_beside(q: Asked, of: Source)
    ensures
        tables::joined::union_source(q, of).beside is None,
        tables::written_table(q, of).beside is None,
        tables::ranged(q, of).beside is None,
{
}

/// What the proof covers of where a pipeline begins.
#[verifier::spinoff_prover]
proof fn lemma_covered_kinds(q: Asked, of: Source)
    requires
        covers_source(q, of),
    ensures
        of.is is Print || of.is is Of || of.is is Once || of.is is Call || of.is is Union
            || of.is is Written || of.is is Points || (of.is matches Primary::Named(n) && !(
        n.stands is Given)),
{
    hide(covers_tabular);
    hide(super::united::covers_union);
    hide(covers_table_call);
    hide(covers_workspace);
}

/// What a `print` begins with.
#[verifier::spinoff_prover]
proof fn lemma_source_is_print(q: Asked, of: Source)
    requires
        of.is is Print,
    ensures
        source(q, of) == tables::printed(q, of),
{
}

/// What a name begins with.
#[verifier::spinoff_prover]
proof fn lemma_source_is_named(q: Asked, of: Source)
    requires
        of.is is Named,
    ensures
        of.is matches Primary::Named(n) ==> source(q, of) == named_table(q, n),
{
}

/// What a pipeline in brackets begins with.
#[verifier::spinoff_prover]
proof fn lemma_source_is_of(q: Asked, of: Source)
    requires
        of.is is Of || of.is is Once,
    ensures
        of.is matches Primary::Of(t) ==> source(q, of) == tabled(q, t),
        of.is matches Primary::Once(t) ==> source(q, of) == tabled(q, t),
{
}

/// What a call begins with.
#[verifier::spinoff_prover]
proof fn lemma_source_is_call(q: Asked, of: Source)
    requires
        of.is is Call,
    ensures
        of.is matches Primary::Call(e) ==> source(q, of) == tables::called_table(q, *e),
{
}

/// What a `union` begins with.
#[verifier::spinoff_prover]
proof fn lemma_source_is_union(q: Asked, of: Source)
    requires
        of.is is Union,
    ensures
        source(q, of) == tables::joined::union_source(q, of),
{
}

/// What a `datatable` begins with.
#[verifier::spinoff_prover]
proof fn lemma_source_is_written(q: Asked, of: Source)
    requires
        of.is is Written,
    ensures
        source(q, of) == tables::written_table(q, of),
{
}

/// What a `range` begins with.
#[verifier::spinoff_prover]
proof fn lemma_source_is_points(q: Asked, of: Source)
    requires
        of.is is Points,
    ensures
        source(q, of) == tables::ranged(q, of),
{
}

/// What a pipeline begins with, by its kind.
#[verifier::spinoff_prover]
proof fn lemma_source_is(q: Asked, of: Source)
    ensures
        of.is is Print ==> source(q, of) == tables::printed(q, of),
        of.is matches Primary::Named(n) ==> source(q, of) == named_table(q, n),
        of.is matches Primary::Of(t) ==> source(q, of) == tabled(q, t),
        of.is matches Primary::Once(t) ==> source(q, of) == tabled(q, t),
        of.is matches Primary::Call(e) ==> source(q, of) == tables::called_table(q, *e),
        of.is is Union ==> source(q, of) == tables::joined::union_source(q, of),
        of.is is Written ==> source(q, of) == tables::written_table(q, of),
        of.is is Points ==> source(q, of) == tables::ranged(q, of),
{
    hide(source);
    match of.is {
        Primary::Print(_) => lemma_source_is_print(q, of),
        Primary::Named(_) => lemma_source_is_named(q, of),
        Primary::Of(_) | Primary::Once(_) => lemma_source_is_of(q, of),
        Primary::Call(_) => lemma_source_is_call(q, of),
        Primary::Union(_) => lemma_source_is_union(q, of),
        Primary::Written(..) => lemma_source_is_written(q, of),
        Primary::Points(..) => lemma_source_is_points(q, of),
        _ => {},
    }
}

/// So has one of this kind.
#[verifier::spinoff_prover]
proof fn lemma_source_printed(q: Asked, of: Source)
    requires
        of.is is Print,
    ensures
        source(q, of).beside is None,
{
    hide(source);
    lemma_source_is(q, of);
    lemma_printed_beside(q, of);
}

/// So has one of this kind.
#[verifier::spinoff_prover]
proof fn lemma_source_named(q: Asked, of: Source)
    requires
        of.is matches Primary::Named(n) && !(n.stands is Given),
    ensures
        source(q, of).beside is None,
{
    hide(source);
    lemma_source_is(q, of);
    if let Primary::Named(n) = of.is {
        lemma_named_beside(q, n);
    }
}

/// So has one of this kind.
#[verifier::spinoff_prover]
proof fn lemma_source_nested(q: Asked, of: Source)
    requires
        of.is is Of || of.is is Once,
    ensures
        source(q, of).beside is None,
{
    hide(source);
    lemma_source_is(q, of);
    match of.is {
        Primary::Of(t) => lemma_tabled_beside(q, t),
        Primary::Once(t) => lemma_tabled_beside(q, t),
        _ => {},
    }
}

/// So has one of this kind.
#[verifier::spinoff_prover]
proof fn lemma_source_called(q: Asked, of: Source)
    requires
        of.is is Call,
    ensures
        source(q, of).beside is None,
{
    hide(source);
    lemma_source_is(q, of);
    if let Primary::Call(e) = of.is {
        lemma_called_beside(q, *e);
    }
}

/// So has one of this kind.
#[verifier::spinoff_prover]
proof fn lemma_source_made(q: Asked, of: Source)
    requires
        of.is is Union || of.is is Written || of.is is Points,
    ensures
        source(q, of).beside is None,
{
    hide(source);
    lemma_source_is(q, of);
    lemma_made_beside(q, of);
}

/// What a pipeline begins with has no parameters beside it.
#[verifier::spinoff_prover]
pub(in crate::kql) proof fn lemma_source_beside(q: Asked, of: Source)
    requires
        covers_source(q, of),
    ensures
        source(q, of).beside is None,
{
    hide(covers_source);
    hide(source);
    lemma_covered_kinds(q, of);
    if of.is is Print {
        lemma_source_printed(q, of);
    } else if of.is is Named {
        lemma_source_named(q, of);
    } else if of.is is Of || of.is is Once {
        lemma_source_nested(q, of);
    } else if of.is is Call {
        lemma_source_called(q, of);
    } else {
        lemma_source_made(q, of);
    }
}

/// With no stage a pipeline gives what it begins with.
proof fn lemma_none_staged(q: Asked, of: Tabular)
    requires
        covers_tabular(q, of),
    ensures
        is_staged(q, of, 0),
    decreases of, 0nat, 0nat,
{
    reveal(is_staged);
    reveal(keeps_to);
    reveal(may_at);
    reveal(shape_at);
    reveal(has_at);
    lemma_source_shape(q, *of.source);
    lemma_source_beside(q, *of.source);
    lemma_blends_itself(source(q, *of.source).may);
}

/// What one stage more is of the meaning.
proof fn lemma_may_next(q: Asked, of: Tabular, n: nat)
    requires
        0 < n <= of.stages@.len(),
        of.stages@[n - 1].is is Search ==> !tags(q),
    ensures
        may_at(q, of, n) == of_shape(
            shape_at(q, of, n),
            may_step(q, may_at(q, of, (n - 1) as nat), of.stages@[n - 1]),
        ),
{
    reveal(may_at);
    reveal(may_step);
    reveal(shape_at);
    let stage = of.stages@[n - 1];
    if stage.is is Search {
        lemma_untagged(
            q,
            may_at(q, of, (n - 1) as nat),
            stage,
            searched_name(of, (n - 1) as nat),
            Some("search_arg0"@),
        );
    }
}

/// The same of its shape.
proof fn lemma_shape_next(q: Asked, of: Tabular, n: nat)
    requires
        0 < n <= of.stages@.len(),
    ensures
        shape_at(q, of, n) == shape_of_step(q, shape_at(q, of, (n - 1) as nat), of.stages@[n - 1]),
{
    reveal(shape_at);
    reveal(shape_of_step);
}

/// The same of the walk.
proof fn lemma_has_next(q: Asked, of: Tabular, n: nat)
    requires
        0 < n <= of.stages@.len(),
    ensures
        has_at(q, of, n) == has_step(q, has_at(q, of, (n - 1) as nat), of.stages@[n - 1]),
{
    reveal(has_at);
    reveal(has_step);
}

/// Each stage is covered, and one after a `sort` keeps to any order.
proof fn lemma_is_right(q: Asked, of: Tabular, m: nat)
    requires
        covers_tabular(q, of),
        m < of.stages@.len(),
    ensures
        is_right(q, has_at(q, of, m), of.stages@[m as int], sorts_first(of.stages@, m)),
{
    reveal(has_at);
    reveal(is_right);
    let stage = of.stages@[m as int];
    if sorts_first(of.stages@, m) {
        let i = choose|i: int| 0 <= i < m && (#[trigger] of.stages@[i]).is is Sort;
        assert(of.stages@[i].is is Sort);
    }
}

/// Whether the first `n` stages make of the table what the pipeline gives.
#[verifier::opaque]
spec fn is_staged(q: Asked, of: Tabular, n: nat) -> bool {
    let (has, may) = (has_at(q, of, n), may_at(q, of, n));
    &&& has == (Tabled { may: has.may, ..may })
    &&& has.beside is None
    &&& keeps_to(has.may, may.may)
    &&& !sorts_first(of.stages@, n) ==> may == has
    &&& same_columns(shape_at(q, of, n), may)
}

/// So they do of one stage more.
proof fn lemma_is_staged_next(q: Asked, of: Tabular, n: nat)
    requires
        0 < n <= of.stages@.len(),
        is_right(
            q,
            has_at(q, of, (n - 1) as nat),
            of.stages@[n - 1],
            sorts_first(of.stages@, (n - 1) as nat),
        ),
        is_staged(q, of, (n - 1) as nat),
    ensures
        is_staged(q, of, n),
    decreases of, 0nat, 1nat,
{
    reveal(is_staged);
    let m = (n - 1) as nat;
    let stage = of.stages@[m as int];
    let sorted = sorts_first(of.stages@, m);
    lemma_stage_more(q, shape_at(q, of, m), has_at(q, of, m), may_at(q, of, m), stage, sorted);
    lemma_may_next(q, of, n);
    lemma_shape_next(q, of, n);
    lemma_has_next(q, of, n);
    if !sorts_first(of.stages@, n) {
        assert(!(stage.is is Sort));
        assert(!sorted) by {
            if sorted {
                let i = choose|i: int| 0 <= i < m && (#[trigger] of.stages@[i]).is is Sort;
                assert(of.stages@[i].is is Sort);
            }
        }
    }
}

/// So all of them do.
proof fn lemma_all_staged(q: Asked, of: Tabular, n: nat)
    requires
        n <= of.stages@.len(),
        covers_tabular(q, of),
    ensures
        is_staged(q, of, n),
    decreases of, n, 1nat,
{
    if n == 0 {
        lemma_none_staged(q, of);
    } else {
        lemma_all_staged(q, of, (n - 1) as nat);
        lemma_is_right(q, of, (n - 1) as nat);
        lemma_is_staged_next(q, of, n);
    }
}

/// What the stages make of the table is what the pipeline gives.
pub(in crate::kql) proof fn lemma_staged(q: Asked, of: Tabular, n: nat)
    requires
        n <= of.stages@.len(),
        covers_tabular(q, of),
    ensures
        ({
            let has = after_stages(q, source(q, *of.source), of.stages@, n);
            &&& has == (Tabled { may: has.may, ..staged(q, of, n) })
            &&& blends(has.may, staged(q, of, n).may)
            &&& (forall|i: int| 0 <= i < n ==> !((#[trigger] of.stages@[i]).is is Sort)) ==> staged(
                q,
                of,
                n,
            ) == has
        }),
        same_columns(tables::shapes::shape_staged(q, of, n), staged(q, of, n)),
    decreases of, n, 2nat,
{
    lemma_all_staged(q, of, n);
    reveal(is_staged);
    reveal(keeps_to);
    reveal(may_at);
    reveal(shape_at);
    reveal(has_at);
}

// ------------------------------------------------------------------ the whole query
/// The rows that a query may give a module: as KQL gives them, and in any order where the
/// query sorts them, for the module leaves the `sort` out and says so.
pub(in crate::kql) open spec fn query_rows(q: Asked, of: Query) -> Rows {
    if sorts(of.body.stages@) {
        in_any_order(tables::query(q, of))
    } else {
        tables::query(q, of)
    }
}

/// Whether the main plan of a module gives, in a run, only what a query's meaning allows.
pub(in crate::kql) open spec fn gives_allowed(q: Asked, of: Query, w: World, at: Scope) -> bool {
    &&& w.module.plans.contains_key("main"@)
    &&& query_rows(q, of)(
        match table(w, w.module.plans["main"@], at) {
            Ok(rows) => Ok(bare_rows(rows)),
            Err(stop) => Err(stop),
        },
    )
}

/// What the module of a query is, where it is what the lowering drafted, and had room for
/// all of it: in every run, what its main plan gives is what KQL's meaning allows.
pub(in crate::kql) open spec fn answers(k: Kql, of: Query, r: Result<Lowered, Refused>) -> bool {
    r matches Ok(it) ==> k.level < super::MOST_LEVELS && k.s.named().len() == 0 && k.made@.len()
        == 0 && it.as_drafted && it.unread@.len() == 0 && it.large@.len() == 0 ==> forall|
        q: Asked,
        w: World,
        at: Scope,
    |
        knows(k, q) && sees(q, w) && w.module == it.module@ && w.left >= w.module.plans.dom().len()
            && bare(at) && covers_tabular(q, of.body) ==> #[trigger] gives_allowed(q, of, w, at)
}

/// A module of some plans whose names differ has as many, and each under its name.
proof fn lemma_plans_there(
    m: means_as::Module,
    named: Seq<(Text, formal::Json)>,
    main: formal::Json,
)
    requires
        all_apart(named),
        module_says(m, named.push(("main"@, main))),
    ensures
        m.plans.contains_key("main"@),
        says_plan(main, m.plans["main"@]),
        forall|i: int|
            0 <= i < named.len() ==> m.plans.contains_key((#[trigger] named[i]).0) && says_plan(
                named[i].1,
                m.plans[named[i].0],
            ),
{
    let all = named.push(("main"@, main));
    lemma_under(all, "main"@, named.len() as int);
    assert(m.plans.dom().contains("main"@));
    assert forall|i: int| 0 <= i < named.len() implies m.plans.contains_key((#[trigger] named[i]).0)
        && says_plan(named[i].1, m.plans[named[i].0]) by {
        assert(all[i] == named[i]);
        assert forall|j: int| i < j < all.len() implies (#[trigger] all[j]).0 != named[i].0 by {
            if j < named.len() {
                assert(all[j] == named[j]);
            }
        }
        lemma_under(all, named[i].0, i);
        assert(m.plans.dom().contains(named[i].0));
    }
}

/// As many plans as have names are among those of a module.
proof fn lemma_enough(m: means_as::Module, named: Seq<(Text, formal::Json)>)
    requires
        all_apart(named),
        forall|i: int| 0 <= i < named.len() ==> m.plans.dom().contains((#[trigger] named[i]).0),
    ensures
        m.plans.dom().len() >= named.len(),
{
    let names = named.map_values(|one: (Text, formal::Json)| one.0);
    assert(names.no_duplicates()) by {
        assert forall|i: int, j: int|
            0 <= i < names.len() && 0 <= j < names.len() && i != j implies names[i] != names[j] by {
            assert(names[i] == named[i].0 && names[j] == named[j].0);
        }
    }
    names.unique_seq_to_set();
    assert(names.to_set().subset_of(m.plans.dom())) by {
        assert forall|n: Text| #[trigger] names.to_set().contains(n) implies m.plans.dom().contains(
            n,
        ) by {
            let i = choose|i: int| 0 <= i < names.len() && names[i] == n;
            assert(named[i].0 == n);
        }
    }
    vstd::set_lib::lemma_len_subset(names.to_set(), m.plans.dom());
}

pub(in crate::kql) proof fn lemma_answers(
    k: Kql,
    begun: Kql,
    done: Kql,
    from: Table,
    r: Table,
    of: Query,
    made: Result<Lowered, Refused>,
)
    requires
        begun.level == k.level,
        k.made@.len() == 0 ==> begun.made@.len() == 0,
        begun.catalog == k.catalog,
        begun.names == k.names,
        begun.told == k.told,
        begun.ordered == k.ordered,
        begun.given@ == k.given@,
        begun.s.named() == k.s.named(),
        begun.s.follows() == k.s.follows(),
        begun.s.large() == k.s.large(),
        k.level < super::MOST_LEVELS ==> walks_tabular(begun, done, from, of.body),
        from.copies.keeps_none() && from.order@.len() == 0 ==> r == from,
        done.work < super::MOST_WORK,
        made matches Ok(it) ==> it.as_drafted ==> it.large@ == done.s.large(),
        made matches Ok(it) ==> it.as_drafted && it.unread@.len() == 0 ==> module_says(
            it.module@,
            done.s.named().push(("main"@, r.plan.formal())),
        ),
    ensures
        answers(k, of, made),
{
    if made is Ok && k.level < super::MOST_LEVELS && k.s.named().len() == 0 && k.made@.len() == 0 {
        let it = made->Ok_0;
        if it.as_drafted && it.unread@.len() == 0 && it.large@.len() == 0 {
            let (named, main) = (done.s.named(), r.plan.formal());
            assert forall|q: Asked, w: World, at: Scope|
                knows(k, q) && sees(q, w) && w.module == it.module@ && w.left
                    >= w.module.plans.dom().len() && bare(at) && covers_tabular(
                    q,
                    of.body,
                ) implies #[trigger] gives_allowed(q, of, w, at) by {
                let t = piped(q, of.body);
                lemma_staged(q, of.body, of.body.stages@.len());
                assert(remembers(begun.s.named(), begun.made@, q)) by {
                    reveal(remembers);
                }
                assert(knows(begun, q));
                assert(makes(begun, done, from, q, t));
                assert(at_work(done, from, q, t));
                assert(had_room(begun, done));
                assert(r == from);
                lemma_plans_there(w.module, named, main);
                lemma_enough(w.module, named);
                super::frame::lemma_said(named, w);
                assert(runs(q, w, named));
                lemma_gives(main, named, q, t, w, w.module.plans["main"@], at);
            }
        }
    }
}

} // verus!
