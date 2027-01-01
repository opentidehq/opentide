//! The table of a plan (specs/mir.md, "Plans").

#[cfg(verus_keep_ghost)]
use crate::held::{
    all_held, lemma_both, lemma_each_column, lemma_each_plan, lemma_each_row, lemma_named,
    lemma_opens, lemma_plan, lemma_table, lemma_well_formed,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::part::{
    Part, one_predicate, one_term, plan, plans_under, reach_terms, set_terms,
};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{
    Fate, Scope as Sees, Stop, Table, Tuple, both as formal_both, each, each_row, taken,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::equation::*;
#[cfg(verus_keep_ghost)]
use opentide_semantics::formed::{extends, rows_well};
#[cfg(verus_keep_ghost)]
use opentide_semantics::lineage::each_same;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{self as formal, World, reached, time_or_missing};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::nodes::{self, stored, unbacked};
#[cfg(verus_keep_ghost)]
use opentide_semantics::spelled::nth_set;
use opentide_semantics::truth::Truth;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value as Means, over};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::Clock;
use opentide_semantics::words::{DropKeep, Edges, Maps};

use crate::apply::apply;
use crate::asked::has_name;
#[cfg(verus_keep_ghost)]
use crate::asked::lists;
use crate::behind::Behind;
use crate::boxed::boxed;
use crate::budget::{Budget, deeper};
use crate::constant::set;
use crate::family;
#[cfg(verus_keep_ghost)]
use crate::family::{
    Family, agrees, all_give, gives, is_here, joined, lemma_joined, lemma_next, lemma_none,
    lemma_stops,
};
use crate::fill::fill;
use crate::given::{Ended, Lacks, Row, place_of};
#[cfg(verus_keep_ghost)]
use crate::given::{given_by, lemma_open_both, lemma_place};
use crate::group::group;
use crate::join::join;
use crate::keep::keep;
use crate::keyed::{map_again, one};
use crate::module::{Module, Naming, Plan, Predicate, Reach, Term};
use crate::option::{span_above, word};
use crate::path::path;
use crate::rows;
#[cfg(verus_keep_ghost)]
use crate::rows::{lemma_no_rows, rows_give, to_table};
use crate::scan::scan;
use crate::scope::{Bound, Here, Scope, Sides};
#[cfg(verus_keep_ghost)]
use crate::scope::{bound_of, scope_is, sides_of};
use crate::sequence::sequence;
use crate::session::session;
#[cfg(verus_keep_ghost)]
use crate::simple::{
    heads, hopping, laid, lemma_filter, lemma_flat, lemma_hop, lemma_map, lemma_written, mapped,
    passes,
};
use crate::size::{hold_expanded, keep_lines};
use crate::source::{kept_fields, read_source};
use crate::spread::{Grid, expand_row, hop_row};
use crate::table::{Line, lay, same_line, stay};
#[cfg(verus_keep_ghost)]
use crate::table::{ids_of, line_of, lines_of, naming_if, paired, tag_of};
#[cfg(verus_keep_ghost)]
use crate::terms::{of_terms, to_value, to_values};
use crate::terms::{pred, term, terms, time};
use crate::value::Value;
#[cfg(verus_keep_ghost)]
use crate::value::{record_of, value_of, values_of};
#[cfg(verus_keep_ghost)]
use crate::view::{
    chosen, columns_of, module_of, named, named_plans_of, names_of, naming_of, plan_of, plans_of,
    predicate_of, reach_of, renames_of, rows_of, span_of, term_of, terms_of,
};
use crate::window::window;
use crate::work::{choose_columns, search_sources};

verus! {

/// The tables of some plans.
pub open(crate) spec fn of_plans(xs: Seq<means::Plan>) -> Family<Table> {
    |f: World, s: Sees| nth_plan(f, xs, s)
}

/// The table of the plan with this number.
pub open(crate) spec fn nth_plan(f: World, xs: Seq<means::Plan>, s: Sees) -> spec_fn(int) -> Fate<
    Table,
> {
    |i: int| formal::table(f, xs[i], s.part(i as nat))
}

/// The values of the terms of some columns.
pub open(crate) spec fn of_sets(set: Seq<(Text, means::Term)>) -> Family<Means> {
    |f: World, s: Sees| nth_set(f, set, s)
}

/// Some tables, to the definition.
pub open(crate) spec fn tables_of(of: Seq<Vec<Line>>) -> Seq<Table> {
    of.map_values(|x: Vec<Line>| lines_of(x@))
}

/// The same, or why there are none.
pub open(crate) spec fn to_tables(r: Result<Vec<Vec<Line>>, Ended>) -> Result<Seq<Table>, Ended> {
    match r {
        Ok(of) => Ok(tables_of(of@)),
        Err(why) => Err(why),
    }
}

/// The rows of which a predicate is true.
pub open(crate) spec fn of_passing(p: means::Predicate, rows: Table) -> Family<Table> {
    |f: World, s: Sees| passes(f, p, s.part(9), rows)
}

/// The rows with their new columns.
pub open(crate) spec fn of_mapped(
    set: Seq<(Text, means::Term)>,
    keep: Option<means::Naming>,
    drop: means::Naming,
    rows: Table,
) -> Family<Table> {
    |f: World, s: Sees| mapped(f, set, keep, drop, s.part(9), rows)
}

/// The rows written.
pub open(crate) spec fn of_laid(columns: Seq<Text>, rows: Seq<Seq<means::Term>>) -> Family<Table> {
    |f: World, s: Sees| laid(f, columns, rows, s.part(9))
}

/// Whether this is the table of a plan.
pub open(crate) spec fn is_table(
    w: Here,
    at: Scope,
    p: means::Plan,
    r: Result<Vec<Line>, Ended>,
) -> bool {
    forall|f: World, s: Sees|
        is_here(w, at, f, s) ==> agrees(w, to_table(r), #[trigger] formal::table(f, p, s))
}

/// The tables of some plans, one by one.
pub(crate) proof fn lemma_tables(f: World, xs: Seq<means::Plan>, s: Sees)
    ensures
        formal::tables(f, xs, s) == each(xs.len(), nth_plan(f, xs, s)),
{
    reveal(formal::tables);
    broadcast use each_same;

}

} // verus!

/// The table of a plan.
#[verus_verify(spinoff_prover, rlimit(40))]
#[verus_spec(r =>
    requires
        all_held(*w, plan(plan_of(*p))),
    ensures
        is_table(*w, at, plan_of(*p), r),
    decreases w.left, *p, 2 * usize::MAX as nat + 20,
)]
pub(crate) fn table(w: &Here<'_>, p: &Plan, at: Scope<'_>) -> Result<Vec<Line>, Ended> {
    let before = w.budget.held();
    let at = deeper(w, at)?;
    let rows = match p {
        Plan::Source { .. } | Plan::Alerts { .. } => events(w, p, at),
        Plan::Reference { .. } => reference(w, p, at),
        Plan::Values { .. } => values(w, p, at),
        Plan::Ref { .. } => referred(w, p, at),
        Plan::Filter { .. } => filtered(w, p, at),
        Plan::Map { .. } => with_columns(w, p, at),
        Plan::Union { .. } => united(w, p, at),
        Plan::Expand { .. } => expand(w, p, at),
        Plan::Hop { .. } => hop(w, p, at),
        Plan::Write { .. } => written(w, p, at),
        Plan::Group { .. } => group(w, p, at),
        Plan::Window { .. } => window(w, p, at),
        Plan::Session { .. } => session(w, p, at),
        Plan::Keep { .. } => keep(w, p, at),
        Plan::Scan { .. } => scan(w, p, at),
        Plan::Fill { .. } => fill(w, p, at),
        Plan::Join { .. } => join(w, p, at),
        Plan::Apply { .. } => apply(w, p, at),
        Plan::Path { .. } => path(w, p, at),
        Plan::Sequence { .. } => sequence(w, p, at),
        Plan::Opaque { .. } => boxed(w, p, at),
    }?;
    w.budget.spend(rows.len() as u64)?;
    keep_lines(w.budget, before, &rows)?;
    Ok(rows)
}

verus! {

/// What a node makes of its input's table, in a world and a scope.
#[cfg(verus_keep_ghost)]
pub(crate) type Node = spec_fn(Table) -> spec_fn(World, Sees) -> Fate<Table>;

/// Whether a plan's table is what this node makes of its input's.
pub open(crate) spec fn is_node(
    w: Here,
    at: Scope,
    p: means::Plan,
    input: means::Plan,
    node: Node,
) -> bool {
    forall|f: World, s: Sees|
        is_here(w, at, f, s) ==> #[trigger] formal::table(f, p, s) == match formal::table(
            f,
            input,
            s.part(0),
        ) {
            Err(stop) => Err(stop),
            Ok(rows) => node(rows)(f, s),
        }
}

/// Whether this is what a node makes of these rows.
pub open(crate) spec fn makes(
    w: Here,
    at: Scope,
    node: Node,
    rows: Table,
    r: Result<Vec<Line>, Ended>,
) -> bool {
    forall|f: World, s: Sees|
        is_here(w, at, f, s) ==> agrees(w, to_table(r), #[trigger] node(rows)(f, s))
}

/// A node's table, from its input's and what it makes of that.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_node(
    w: Here,
    at: Scope,
    p: means::Plan,
    input: means::Plan,
    node: Node,
    found: Result<Vec<Line>, Ended>,
    r: Result<Vec<Line>, Ended>,
)
    requires
        is_node(w, at, p, input, node),
        is_table(w, at, input, found),
        match found {
            Ok(rows) => makes(w, at, node, lines_of(rows@), r),
            Err(why) => r == Err::<Vec<Line>, Ended>(why),
        },
    ensures
        is_table(w, at, p, r),
{
    assert forall|f: World, s: Sees| is_here(w, at, f, s) implies agrees(
        w,
        to_table(r),
        #[trigger] formal::table(f, p, s),
    ) by {
        assert(is_here(w, at, f, s.part(0)));
        assert(agrees(w, to_table(found), formal::table(f, input, s.part(0))));
        if let Ok(rows) = found {
            assert(agrees(w, to_table(r), node(lines_of(rows@))(f, s)));
        }
    }
}

/// A table that drops the row, beside a part of its node: that part may still
/// fail the run.
pub open(crate) spec fn after_dropped<X>(beside: Fate<X>) -> Fate<Table> {
    match beside {
        Err(stop) => Err(stop),
        Ok(_) => Err(Stop::Row),
    }
}

/// The same as [`is_node`], for a node with a part that stands beside its
/// input.
pub open(crate) spec fn is_beside<X>(
    w: Here,
    at: Scope,
    p: means::Plan,
    input: means::Plan,
    beside: spec_fn(World, Sees) -> Fate<X>,
    node: Node,
) -> bool {
    forall|f: World, s: Sees|
        is_here(w, at, f, s) ==> #[trigger] formal::table(f, p, s) == match formal::table(
            f,
            input,
            s.part(0),
        ) {
            Err(Stop::Row) => after_dropped(beside(f, s)),
            Err(stop) => Err(stop),
            Ok(rows) => node(rows)(f, s),
        }
}

/// The table of such a node. Where the input drops the row, `r` is what is left
/// once the part beside it is computed.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_beside<X>(
    w: Here,
    at: Scope,
    p: means::Plan,
    input: means::Plan,
    beside: spec_fn(World, Sees) -> Fate<X>,
    node: Node,
    found: Result<Vec<Line>, Ended>,
    r: Result<Vec<Line>, Ended>,
)
    requires
        is_beside(w, at, p, input, beside, node),
        is_table(w, at, input, found),
        match found {
            Ok(rows) => makes(w, at, node, lines_of(rows@), r),
            Err(Ended::Row) => forall|f: World, s: Sees|
                is_here(w, at, f, s) ==> agrees(
                    w,
                    to_table(r),
                    #[trigger] after_dropped(beside(f, s)),
                ),
            Err(why) => r == Err::<Vec<Line>, Ended>(why),
        },
    ensures
        is_table(w, at, p, r),
{
    assert forall|f: World, s: Sees| is_here(w, at, f, s) implies agrees(
        w,
        to_table(r),
        #[trigger] formal::table(f, p, s),
    ) by {
        assert(is_here(w, at, f, s.part(0)));
        assert(agrees(w, to_table(found), formal::table(f, input, s.part(0))));
        match found {
            Ok(rows) => {
                assert(agrees(w, to_table(r), node(lines_of(rows@))(f, s)));
            },
            Err(Ended::Row) => {
                assert(agrees(w, to_table(r), after_dropped(beside(f, s))));
            },
            _ => {},
        }
    }
}

/// `filter`.
pub open(crate) spec fn filter_node(p: means::Predicate) -> Node {
    |rows: Table| |f: World, s: Sees| each_row(rows.len(), of_passing(p, rows)(f, s))
}

/// `map`.
pub open(crate) spec fn map_node(
    set: Seq<(Text, means::Term)>,
    keep: Option<means::Naming>,
    drop: means::Naming,
) -> Node {
    |rows: Table| |f: World, s: Sees| each_row(rows.len(), of_mapped(set, keep, drop, rows)(f, s))
}

/// It is one.
#[verifier::spinoff_prover]
proof fn lemma_filter_node(w: Here, at: Scope, p: means::Plan)
    ensures
        p matches means::Plan::Filter { input, condition } ==> is_node(
            w,
            at,
            p,
            *input,
            filter_node(condition),
        ),
{
    if let means::Plan::Filter { input, condition } = p {
        assert forall|f: World, s: Sees| is_here(w, at, f, s) implies #[trigger] formal::table(
            f,
            p,
            s,
        ) == match formal::table(f, *input, s.part(0)) {
            Err(stop) => Err(stop),
            Ok(rows) => filter_node(condition)(rows)(f, s),
        } by {
            filter_is(f, p, s);
            if let Ok(rows) = formal::table(f, *input, s.part(0)) {
                lemma_filter(f, condition, s.part(9), rows);
            }
        }
    }
}

/// `union`.
#[verifier::spinoff_prover]
proof fn lemma_union_plan(w: Here, at: Scope, p: means::Plan)
    ensures
        p matches means::Plan::Union { inputs, tag } ==> forall|f: World, s: Sees|
            is_here(w, at, f, s) ==> #[trigger] formal::table(f, p, s) == match each(
                inputs.len(),
                of_plans(inputs)(f, s),
            ) {
                Err(stop) => Err(stop),
                Ok(found) => Ok(nodes::union(found, tag)),
            },
{
    if let means::Plan::Union { inputs, tag } = p {
        assert forall|f: World, s: Sees| is_here(w, at, f, s) implies #[trigger] formal::table(
            f,
            p,
            s,
        ) == match each(inputs.len(), of_plans(inputs)(f, s)) {
            Err(stop) => Err(stop),
            Ok(found) => Ok(nodes::union(found, tag)),
        } by {
            union_is(f, p, s);
            lemma_tables(f, inputs, s);
        }
    }
}

/// It is one.
#[verifier::spinoff_prover]
proof fn lemma_map_node(w: Here, at: Scope, p: means::Plan)
    ensures
        p matches means::Plan::Map { input, set, keep, drop } ==> is_node(
            w,
            at,
            p,
            *input,
            map_node(set, keep, drop),
        ),
{
    if let means::Plan::Map { input, set, keep, drop } = p {
        assert forall|f: World, s: Sees| is_here(w, at, f, s) implies #[trigger] formal::table(
            f,
            p,
            s,
        ) == match formal::table(f, *input, s.part(0)) {
            Err(stop) => Err(stop),
            Ok(rows) => map_node(set, keep, drop)(rows)(f, s),
        } by {
            map_is(f, p, s);
            if let Ok(rows) = formal::table(f, *input, s.part(0)) {
                lemma_map(f, set, keep, drop, s.part(9), rows);
            }
        }
    }
}

} // verus!

/// "The rows whose predicate is true."
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    requires
        all_held(*w, plan(plan_of(*p))),
        p is Filter,
    ensures
        is_table(*w, at, plan_of(*p), r),
    decreases w.left, *p, 0nat,
)]
fn filtered(w: &Here<'_>, p: &Plan, at: Scope<'_>) -> Result<Vec<Line>, Ended> {
    let Plan::Filter { input, condition } = p else {
        return Err(Ended::Lacks(Lacks::Module));
    };
    proof! { lemma_plan(module_of(*w.module), *p); }
    proof! { lemma_filter_node(*w, at, plan_of(*p)); }
    let rows = match table(w, input, at) {
        Ok(rows) => rows,
        Err(why) => {
            proof! {
                lemma_node(
                    *w,
                    at,
                    plan_of(*p),
                    plan_of(**input),
                    filter_node(predicate_of(*condition)),
                    Err(why),
                    Err(why),
                );
            }
            return Err(why);
        }
    };
    let r = filter(w, condition, &rows, at);
    proof! {
        lemma_node(
            *w,
            at,
            plan_of(*p),
            plan_of(**input),
            filter_node(predicate_of(*condition)),
            Ok(rows),
            r,
        );
    }
    r
}

/// "Each row with the new columns."
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    requires
        all_held(*w, plan(plan_of(*p))),
        p is Map,
    ensures
        is_table(*w, at, plan_of(*p), r),
    decreases w.left, *p, 0nat,
)]
fn with_columns(w: &Here<'_>, p: &Plan, at: Scope<'_>) -> Result<Vec<Line>, Ended> {
    let Plan::Map {
        input,
        set,
        keep,
        drop,
    } = p
    else {
        return Err(Ended::Lacks(Lacks::Module));
    };
    proof! { lemma_plan(module_of(*w.module), *p); }
    proof! { lemma_map_node(*w, at, plan_of(*p)); }
    proof_decl! {
        let ghost node = map_node(columns_of(*set), naming_if(*keep), naming_of(*drop));
    }
    let rows = match table(w, input, at) {
        Ok(rows) => rows,
        Err(why) => {
            proof! {
                lemma_node(*w, at, plan_of(*p), plan_of(**input), node, Err(why), Err(why));
            }
            return Err(why);
        }
    };
    let r = map(w, set, keep, drop, &rows, at);
    proof! { lemma_node(*w, at, plan_of(*p), plan_of(**input), node, Ok(rows), r); }
    r
}

/// "Every row of every input."
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    requires
        all_held(*w, plan(plan_of(*p))),
        p is Union,
    ensures
        is_table(*w, at, plan_of(*p), r),
    decreases w.left, *p, 0nat,
)]
fn united(w: &Here<'_>, p: &Plan, at: Scope<'_>) -> Result<Vec<Line>, Ended> {
    let Plan::Union { inputs, tag } = p else {
        return Err(Ended::Lacks(Lacks::Module));
    };
    proof! { lemma_plan(module_of(*w.module), *p); }
    proof! { lemma_union_plan(*w, at, plan_of(*p)); }
    let of = tables(w, inputs, at)?;
    union(&of, tag)
}

/// "The input unchanged."
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    requires
        all_held(*w, plan(plan_of(*p))),
        p is Write,
    ensures
        is_table(*w, at, plan_of(*p), r),
    decreases w.left, *p, 0nat,
)]
fn written(w: &Here<'_>, p: &Plan, at: Scope<'_>) -> Result<Vec<Line>, Ended> {
    let Plan::Write { input, .. } = p else {
        return Err(Ended::Lacks(Lacks::Module));
    };
    proof! { lemma_plan(module_of(*w.module), *p); }
    let r = table(w, input, at);
    proof! {
        assert forall|f: World, s: Sees| is_here(*w, at, f, s) implies agrees(
            *w,
            to_table(r),
            #[trigger] formal::table(f, plan_of(*p), s),
        ) by {
            write_is(f, plan_of(*p), s);
        }
    }
    r
}

verus! {

/// The times a source's window goes from and to, and its edges.
pub open(crate) spec fn bounds(f: World, reach: means::Reach, own: Sees) -> Fate<
    (Means, Means, Edges),
> {
    match reach {
        means::Reach::Run => Ok(
            (time_or_missing(f.run.start), time_or_missing(f.run.end), f.run.edges),
        ),
        means::Reach::All => Ok((Means::Missing, Means::Missing, Edges::RightOpen)),
        means::Reach::Between(from, to) => match formal_both(
            formal::term(f, from, own.part(0)),
            formal::term(f, to, own.part(1)),
        ) {
            Err(stop) => Err(stop),
            Ok((from, to)) => Ok((from, to, Edges::RightOpen)),
        },
    }
}

/// The rows of a source are those between its bounds.
proof fn lemma_reached(
    f: World,
    names: Seq<Text>,
    clock: means::Choice<Clock>,
    reach: means::Reach,
    own: Sees,
)
    ensures
        reached(f, names, clock, reach, own) == match bounds(f, reach, own) {
            Ok((from, to, edges)) => Ok(
                nodes::source(f.run.events, names, taken(f.env, clock), from, to, edges),
            ),
            Err(stop) => Err(stop),
        },
{
    reveal(reached);
}

/// Bounds, to the definition.
pub open(crate) spec fn to_bounds(r: Result<(Value, Value, Edges), Ended>) -> Result<
    (Means, Means, Edges),
    Ended,
> {
    match r {
        Ok((from, to, edges)) => Ok((value_of(from), value_of(to), edges)),
        Err(why) => Err(why),
    }
}

} // verus!

/// The times a source's window goes from and to, and its edges.
#[verus_spec(r =>
    requires
        all_held(*w, reach_terms(reach_of(*window))),
    ensures
        forall|f: World, s: Sees| is_here(*w, at, f, s) ==> agrees(
            *w,
            to_bounds(r),
            #[trigger] bounds(f, reach_of(*window), s),
        ),
    decreases w.left, *window,
)]
fn window_of(w: &Here<'_>, window: &Reach, at: Scope<'_>) -> Result<(Value, Value, Edges), Ended> {
    match window {
        Reach::Run => Ok((time(w.times.start), time(w.times.end), w.edges)),
        Reach::All => Ok((Value::Missing, Value::Missing, Edges::RightOpen)),
        Reach::Between(from, to) => {
            proof! {
                lemma_both(module_of(*w.module), one_term(term_of(*from)), one_term(term_of(*to)));
            }
            let found = term(w, from, at);
            proof_decl! { let ghost a = to_value(found); }
            proof! {
                assert forall|f: World, s: Sees| is_here(*w, at, f, s) implies agrees(
                    *w,
                    a,
                    #[trigger] formal::term(f, term_of(*from), s.part(0)),
                ) by {
                    assert(is_here(*w, at, f, s.part(0)));
                }
            }
            // After a dropped row the other bound may still fail the run.
            let first = match found {
                Ok(v) => Ok(v),
                Err(Ended::Row) => Err(Ended::Row),
                Err(why) => {
                    proof! {
                        assert forall|f: World, s: Sees| is_here(*w, at, f, s) implies agrees(
                            *w,
                            Err(why),
                            #[trigger] formal_both(
                                formal::term(f, term_of(*from), s.part(0)),
                                formal::term(f, term_of(*to), s.part(1)),
                            ),
                        ) by {
                            assert(agrees(*w, a, formal::term(f, term_of(*from), s.part(0))));
                        }
                    }
                    return Err(why);
                }
            };
            let second = term(w, to, at);
            proof_decl! { let ghost b = to_value(second); }
            proof! {
                assert forall|f: World, s: Sees| is_here(*w, at, f, s) implies agrees(
                    *w,
                    joined(to_value(first), b),
                    #[trigger] formal_both(
                        formal::term(f, term_of(*from), s.part(0)),
                        formal::term(f, term_of(*to), s.part(1)),
                    ),
                ) by {
                    assert(is_here(*w, at, f, s.part(0)));
                    assert(is_here(*w, at, f, s.part(1)));
                    lemma_joined(
                        *w,
                        to_value(first),
                        b,
                        formal::term(f, term_of(*from), s.part(0)),
                        formal::term(f, term_of(*to), s.part(1)),
                    );
                }
            }
            let (from, to) = family::both(first, second)?;
            Ok((from, to, Edges::RightOpen))
        }
    }
}

/// "One row per event of the named sources whose clock is in the window."
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    requires
        all_held(*w, plan(plan_of(*p))),
        p is Source || p is Alerts,
    ensures
        is_table(*w, at, plan_of(*p), r),
    decreases w.left, *p, 0nat,
)]
fn events(w: &Here<'_>, p: &Plan, at: Scope<'_>) -> Result<Vec<Line>, Ended> {
    proof! { lemma_plan(module_of(*w.module), *p); }
    proof! {
        lemma_opens(*w, Part::Plan(plan_of(*p)), Seq::empty());
        broadcast use lemma_open_both;
    }
    let mut one: Vec<String> = Vec::new();
    let (names, clock, window) = match p {
        Plan::Source {
            names,
            clock,
            window,
        } => (names, clock, window),
        Plan::Alerts {
            rule,
            clock,
            window,
        } => {
            proof! { reveal_strlit("alerts:"); }
            let mut name = "alerts:".to_owned();
            name.push_str(rule);
            one.push(name);
            proof! { assert(names_of(one) =~= seq!["alerts:"@ + rule@]); }
            (&one, clock, window)
        }
        _ => return Err(Ended::Lacks(Lacks::Module)),
    };
    proof! {
        assert forall|f: World, s: Sees| is_here(*w, at, f, s) implies #[trigger] formal::table(
            f,
            plan_of(*p),
            s,
        ) == (match bounds(f, reach_of(*window), s.part(9)) {
            Ok((from, to, edges)) => Ok(
                nodes::source(
                    f.run.events,
                    names_of(*names),
                    taken(f.env, chosen(*clock)),
                    from,
                    to,
                    edges,
                ),
            ),
            Err(stop) => Err(stop),
        }) && is_here(*w, at, f, s.part(9)) by {
            if p is Source {
                source_is(f, plan_of(*p), s);
            } else {
                alerts_is(f, plan_of(*p), s);
            }
            lemma_reached(f, names_of(*names), chosen(*clock), reach_of(*window), s.part(9));
            assert(is_here(*w, at, f, s.part(9)));
        }
    }
    let (from, to, edges) = window_of(w, window, at)?;
    let clock = word(w.env, clock)?;
    search_sources(w.budget, names, w.events, clock, (&from, &to, edges))?;
    Ok(read_source(w.events, names, clock, &from, &to, edges))
}

/// "The reference table in the environment."
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    requires
        all_held(*w, plan(plan_of(*p))),
        p is Reference,
    ensures
        is_table(*w, at, plan_of(*p), r),
)]
fn reference(w: &Here<'_>, p: &Plan, at: Scope<'_>) -> Result<Vec<Line>, Ended> {
    let Plan::Reference { name, .. } = p else {
        return Err(Ended::Lacks(Lacks::Module));
    };
    let _ = at;
    proof! { lemma_table(*w, *p); }
    let rows = w.env.reference(name)?;
    let r = read_reference(rows);
    proof! {
        assert forall|f: World, s: Sees| is_here(*w, at, f, s) implies agrees(
            *w,
            Ok(lines_of(r@)),
            #[trigger] formal::table(f, plan_of(*p), s),
        ) by {
            reference_is(f, plan_of(*p), s);
            assert(given_by(*w.env).references.contains_key(name@));
        }
    }
    Ok(r)
}

/// The rows of a reference table: a column that is null is one a row lacks.
#[verus_spec(r =>
    ensures
        lines_of(r@) == unbacked(
            crate::given::rows_of(rows@).map_values(|row: Record| stored(row)),
        ),
)]
fn read_reference(rows: &Vec<Row>) -> Vec<Line> {
    let mut out: Vec<Line> = Vec::with_capacity(rows.len());
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= rows@.len(),
            out@.len() == i,
            forall|k: int| 0 <= k < i ==> line_of(#[trigger] out@[k]) == (Tuple {
                row: stored(record_of(rows@[k])),
                behind: Set::empty(),
            }),
        decreases rows@.len() - i,
    ))]
    while i < rows.len() {
        let behind = Behind::none();
        proof! { assert(behind.ids() == Set::<Text>::empty()); }
        out.push(Line::new(kept_fields(&rows[i]), behind));
        i += 1;
    }
    proof! {
        assert(lines_of(out@) =~= unbacked(
            crate::given::rows_of(rows@).map_values(|row: Record| stored(row)),
        ));
    }
    out
}

/// "A named plan of the module."
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    requires
        all_held(*w, plan(plan_of(*p))),
        p is Ref,
    ensures
        is_table(*w, at, plan_of(*p), r),
    decreases w.left, *p, 0nat,
)]
fn referred(w: &Here<'_>, p: &Plan, at: Scope<'_>) -> Result<Vec<Line>, Ended> {
    let Plan::Ref { plan } = p else {
        return Err(Ended::Lacks(Lacks::Module));
    };
    let found = plan_named(w.module, plan);
    proof! {
        // The module is well formed, so the name is one of its plans.
        let m = module_of(*w.module);
        lemma_plan(m, *p);
        lemma_well_formed(m, opentide_semantics::part::plan(plan_of(*p)));
        lemma_named(m, plan@);
        assert forall|f: World, s: Sees| is_here(*w, at, f, s) implies #[trigger] formal::table(
            f,
            plan_of(*p),
            s,
        ) == (if w.left == 0 || found is None {
            Ok(Seq::empty())
        } else {
            formal::table(
                f.deeper(),
                plan_of(*found->Some_0),
                if module_of(*w.module).once.contains(plan@) {
                    Sees::empty(
                        opentide_semantics::env::Site {
                            run: s.site.run,
                            way: seq![opentide_semantics::env::Crumb::Plan(plan@)],
                        },
                    )
                } else {
                    Sees { site: s.site.at(opentide_semantics::env::Crumb::Plan(plan@)), ..s }
                },
            )
        }) by {
            ref_is(f, plan_of(*p), s);
        }
    }
    let nothing: Vec<Line> = Vec::new();
    proof! { assert(lines_of(nothing@) =~= Seq::empty()); }
    let Some(found) = found else {
        return Ok(nothing);
    };
    if w.left == 0 {
        return Ok(nothing);
    }
    let deeper = Here {
        left: w.left - 1,
        ..*w
    };
    if once(w.module, plan) {
        let row: Row = Vec::new();
        proof! { assert(record_of(row) =~= Seq::empty()); }
        table(
            &deeper,
            found,
            Scope {
                row: &row,
                of: &Sides::Nothing,
                params: &Bound::Nothing,
                elements: &Bound::Nothing,
                deep: at.deep,
            },
        )
    } else {
        table(&deeper, found, at)
    }
}

/// The plan with a name.
#[verus_spec(r =>
    ensures
        match r {
            Some(p) => module_of(*m).plans.contains_key(name@) && module_of(*m).plans[name@] == plan_of(*p),
            None => !module_of(*m).plans.contains_key(name@),
        },
)]
pub(crate) fn plan_named<'a>(m: &'a Module, name: &str) -> Option<&'a Plan> {
    proof_decl! { let ghost all = named_plans_of(m.plans); }
    let place = place_of(&m.plans, name);
    proof! {
        assert forall|k: int| 0 <= k < all.len() implies (#[trigger] all[k]).0 == m.plans@[k].0@ by {}
        match place {
            Some(i) => lemma_place(all, name@, Some(i as int)),
            None => lemma_place(all, name@, None),
        }
    }
    match place {
        Some(i) => Some(&m.plans[i].1),
        None => None,
    }
}

/// Whether a plan is "evaluated once per run".
#[verus_spec(r =>
    ensures
        r == module_of(*m).once.contains(name@),
)]
fn once(m: &Module, name: &str) -> bool {
    proof! {
        let all = names_of(m.once);
        if all.contains(name@) {
            let i = choose|i: int| 0 <= i < all.len() && all[i] == name@;
            assert(m.once@[i]@ == name@);
        }
        if lists(m.once@, name@) {
            let i = choose|i: int| 0 <= i < m.once@.len() && (#[trigger] m.once@[i])@ == name@;
            assert(all[i] == name@);
        }
    }
    has_name(&m.once, name)
}

verus! {

/// The options of an `expand`.
#[cfg(verus_keep_ghost)]
pub ghost struct Expands {
    /// The list columns, and the names of their elements.
    pub columns: Seq<(Text, Text)>,
    /// The column of an element's place.
    pub index: Option<Text>,
    /// What it does when no column gives an element and one is missing.
    pub missing: means::Choice<DropKeep>,
    /// What it does when no column gives an element and none is missing.
    pub empty: means::Choice<DropKeep>,
    /// What a map gives.
    pub maps: means::Choice<Maps>,
}

/// The rows a row gives by its lists.
pub open(crate) spec fn expanding(f: World, of: Expands) -> spec_fn(Tuple) -> Table {
    |t: Tuple|
        nodes::expanded(
            t,
            of.columns,
            of.index,
            taken(f.env, of.missing),
            taken(f.env, of.empty),
            taken(f.env, of.maps),
        )
}

/// The rows of an `expand`.
pub open(crate) spec fn of_expanded(of: Expands, rows: Table) -> Family<Table> {
    |f: World, s: Sees| |i: int| Ok(expanding(f, of)(rows[i]))
}

/// `expand`.
pub open(crate) spec fn expand_node(of: Expands) -> Node {
    |rows: Table| |f: World, s: Sees| each_row(rows.len(), of_expanded(of, rows)(f, s))
}

/// It is one.
#[verifier::spinoff_prover]
proof fn lemma_expand_node(w: Here, at: Scope, p: means::Plan)
    ensures
        p matches means::Plan::Expand { input, columns, index, missing, empty, maps } ==> is_node(
            w,
            at,
            p,
            *input,
            expand_node(Expands { columns, index, missing, empty, maps }),
        ),
{
    if let means::Plan::Expand { input, columns, index, missing, empty, maps } = p {
        let of = Expands { columns, index, missing, empty, maps };
        assert forall|f: World, s: Sees| is_here(w, at, f, s) implies #[trigger] formal::table(
            f,
            p,
            s,
        ) == match formal::table(f, *input, s.part(0)) {
            Err(stop) => Err(stop),
            Ok(rows) => expand_node(of)(rows)(f, s),
        } by {
            expand_is(f, p, s);
            if let Ok(rows) = formal::table(f, *input, s.part(0)) {
                lemma_flat(rows.len(), rows, expanding(f, of));
                assert(rows.take(rows.len() as int) =~= rows);
                assert(rows.map_values(expanding(f, of)) =~= rows.map_values(
                    |t: Tuple|
                        nodes::expanded(
                            t,
                            columns,
                            index,
                            taken(f.env, missing),
                            taken(f.env, empty),
                            taken(f.env, maps),
                        ),
                ));
            }
        }
    }
}

/// The options of a `hop`.
#[cfg(verus_keep_ghost)]
pub ghost struct Hops {
    /// The time it goes by.
    pub time: means::Term,
    /// How long a window is.
    pub size: means::Choice<int>,
    /// How far apart the points are.
    pub step: means::Choice<int>,
    /// A point of the grid.
    pub origin: Option<means::Term>,
    /// Whether a window that reaches past what the run reads stays.
    pub partial: means::Choice<DropKeep>,
    /// The names of the columns of its start and its end.
    pub names: (Text, Text),
}

/// A term that may not be there, to the definition.
pub open(crate) spec fn term_if(of: Option<Term>) -> Option<means::Term> {
    match of {
        Some(of) => Some(term_of(of)),
        None => None,
    }
}

/// Where a grid is held.
pub open(crate) spec fn origin_of(f: World, origin: Option<means::Term>, own: Sees) -> Fate<Means> {
    match origin {
        Some(origin) => formal::term(f, origin, own.part(0)),
        None => Ok(Means::Time(0)),
    }
}

/// The rows of a `hop` whose grid is held at a time.
pub open(crate) spec fn of_hopped(of: Hops, origin: int, rows: Table) -> Family<Table> {
    |f: World, s: Sees|
        hopping(
            f,
            of.time,
            (taken(f.env, of.size), taken(f.env, of.step), origin, taken(f.env, of.partial)),
            of.names,
            s.part(9).part(1),
            rows,
        )
}

/// What stands beside the input of a `hop`.
pub open(crate) spec fn hop_beside(of: Hops) -> spec_fn(World, Sees) -> Fate<Means> {
    |f: World, s: Sees| origin_of(f, of.origin, s.part(9))
}

/// `hop`.
pub open(crate) spec fn hop_node(of: Hops) -> Node {
    |rows: Table|
        |f: World, s: Sees|
            match origin_of(f, of.origin, s.part(9)) {
                Err(stop) => Err(stop),
                Ok(origin) => match opentide_semantics::value::one(origin) {
                    Means::Time(origin) => each_row(rows.len(), of_hopped(of, origin, rows)(f, s)),
                    _ => Ok(Seq::empty()),
                },
            }
}

/// It is one.
#[verifier::spinoff_prover]
proof fn lemma_hop_node(w: Here, at: Scope, p: means::Plan)
    ensures
        p matches means::Plan::Hop { input, time, size, step, origin, partial, start, end }
            ==> is_beside(
            w,
            at,
            p,
            *input,
            hop_beside(Hops { time, size, step, origin, partial, names: (start, end) }),
            hop_node(Hops { time, size, step, origin, partial, names: (start, end) }),
        ),
{
    if let means::Plan::Hop { input, time, size, step, origin, partial, start, end } = p {
        let of = Hops { time, size, step, origin, partial, names: (start, end) };
        assert forall|f: World, s: Sees| is_here(w, at, f, s) implies #[trigger] formal::table(
            f,
            p,
            s,
        ) == match formal::table(f, *input, s.part(0)) {
            Err(Stop::Row) => after_dropped(hop_beside(of)(f, s)),
            Err(stop) => Err(stop),
            Ok(rows) => hop_node(of)(rows)(f, s),
        } by {
            hop_is(f, p, s);
            if let (Ok(rows), Ok(from)) = (
                formal::table(f, *input, s.part(0)),
                origin_of(f, origin, s.part(9)),
            ) {
                if let Means::Time(from) = opentide_semantics::value::one(from) {
                    let grid = (
                        taken(f.env, size),
                        taken(f.env, step),
                        from,
                        taken(f.env, partial),
                    );
                    lemma_hop(f, time, grid, (start, end), s.part(9).part(1), rows);
                }
            }
        }
    }
}

} // verus!

/// "One row per element of a list column."
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    requires
        all_held(*w, plan(plan_of(*p))),
        p is Expand,
    ensures
        is_table(*w, at, plan_of(*p), r),
    decreases w.left, *p, 0nat,
)]
fn expand(w: &Here<'_>, p: &Plan, at: Scope<'_>) -> Result<Vec<Line>, Ended> {
    let Plan::Expand {
        input,
        columns,
        index,
        missing,
        empty,
        maps,
    } = p
    else {
        return Err(Ended::Lacks(Lacks::Module));
    };
    proof! { lemma_plan(module_of(*w.module), *p); }
    proof! {
        lemma_opens(*w, Part::Plan(plan_of(*p)), Seq::empty());
        broadcast use lemma_open_both;
    }
    proof! { lemma_expand_node(*w, at, plan_of(*p)); }
    proof_decl! {
        let ghost of = Expands {
            columns: renames_of(*columns),
            index: tag_of(*index),
            missing: chosen(*missing),
            empty: chosen(*empty),
            maps: chosen(*maps),
        };
    }
    let (missing, empty, maps) = (
        word(w.env, missing)?,
        word(w.env, empty)?,
        word(w.env, maps)?,
    );
    let rows = match table(w, input, at) {
        Ok(rows) => rows,
        Err(why) => {
            proof! {
                lemma_node(
                    *w, at, plan_of(*p), plan_of(**input), expand_node(of), Err(why), Err(why));
            }
            return Err(why);
        }
    };
    proof_with! { Ghost(*w), Ghost(at), Ghost(of) }
    let r = expand_rows(w.budget, &rows, columns, index, (missing, empty, maps));
    proof! {
        lemma_node(*w, at, plan_of(*p), plan_of(**input), expand_node(of), Ok(rows), r);
    }
    r
}

/// The same, over the rows.
#[verus_spec(r =>
    with
        Ghost(w): Ghost<Here<'_>>,
        Ghost(at): Ghost<Scope<'_>>,
        Ghost(of): Ghost<Expands>,
    requires
        of.columns == renames_of(*columns),
        of.index == tag_of(*index),
        forall|f: World, s: Sees| #[trigger] is_here(w, at, f, s) ==> taken(f.env, of.missing) == how.0
            && taken(f.env, of.empty) == how.1 && taken(f.env, of.maps) == how.2,
    ensures
        makes(w, at, expand_node(of), lines_of(rows@), r),
)]
fn expand_rows(
    budget: &Budget,
    rows: &Vec<Line>,
    columns: &Vec<(String, String)>,
    index: &Option<String>,
    how: (DropKeep, DropKeep, Maps),
) -> Result<Vec<Line>, Ended> {
    let mut out: Vec<Line> = Vec::new();
    let mut i: usize = 0;
    proof_decl! { let ghost each_one = of_expanded(of, lines_of(rows@)); }
    proof! {
        lemma_no_rows(w, at, each_one);
        assert(lines_of(out@) =~= Seq::empty());
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= rows@.len(),
            of.columns == renames_of(*columns),
            of.index == tag_of(*index),
            forall|f: World, s: Sees| #[trigger] is_here(w, at, f, s) ==> taken(f.env, of.missing)
                == how.0 && taken(f.env, of.empty) == how.1 && taken(f.env, of.maps) == how.2,
            each_one == of_expanded(of, lines_of(rows@)),
            rows_give(w, at, each_one, i as nat, Ok(lines_of(out@))),
        decreases rows@.len() - i,
    ))]
    while i < rows.len() {
        hold_expanded(budget, &rows[i], columns, how.2)?;
        let made = expand_row(&rows[i], columns, index, how.0, how.1, how.2);
        proof! {
            assert(lines_of(rows@)[i as int] == line_of(rows@[i as int]));
            assert(gives(w, at, each_one, i as int, to_table(made)));
        }
        proof_with! { Ghost(w), Ghost(at), Ghost(each_one), Ghost(i as nat), Ghost(rows@.len()) }
        rows::add_rows(&mut out, made)?;
        i += 1;
    }
    Ok(out)
}

/// Why a `hop` whose input drops the row ends: the point its grid is held at
/// stands beside the input.
#[verus_spec(r =>
    with
        Ghost(of): Ghost<Hops>,
    requires
        of.origin == term_if(*origin),
        *origin matches Some(origin) ==> all_held(*w, one_term(term_of(origin))),
    ensures
        forall|f: World, s: Sees| is_here(*w, at, f, s) ==> agrees(
            *w,
            Err::<Table, Ended>(r),
            #[trigger] after_dropped(hop_beside(of)(f, s)),
        ),
    decreases w.left, *origin,
)]
fn hop_dropped(w: &Here<'_>, origin: &Option<Term>, at: Scope<'_>) -> Ended {
    let Some(origin) = origin else {
        return Ended::Row;
    };
    let held = term(w, origin, at);
    proof! {
        assert forall|f: World, s: Sees| is_here(*w, at, f, s) implies agrees(
            *w,
            to_value(held),
            #[trigger] formal::term(f, term_of(*origin), s.part(9).part(0)),
        ) by {
            assert(is_here(*w, at, f, s.part(9).part(0)));
        }
    }
    match held {
        Ok(_) => Ended::Row,
        Err(why) => why,
    }
}

/// "One row per window […] that holds the row's time."
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    requires
        all_held(*w, plan(plan_of(*p))),
        p is Hop,
    ensures
        is_table(*w, at, plan_of(*p), r),
    decreases w.left, *p, 0nat,
)]
fn hop(w: &Here<'_>, p: &Plan, at: Scope<'_>) -> Result<Vec<Line>, Ended> {
    let Plan::Hop {
        input,
        time,
        size,
        step,
        origin,
        partial,
        start,
        end,
    } = p
    else {
        return Err(Ended::Lacks(Lacks::Module));
    };
    proof! { lemma_plan(module_of(*w.module), *p); }
    proof! {
        lemma_opens(*w, Part::Plan(plan_of(*p)), Seq::empty());
        broadcast use lemma_open_both;
    }
    proof! { lemma_hop_node(*w, at, plan_of(*p)); }
    proof_decl! {
        let ghost of = Hops {
            time: term_of(*time),
            size: span_of(*size),
            step: span_of(*step),
            origin: term_if(*origin),
            partial: chosen(*partial),
            names: (start@, end@),
        };
    }
    let (size, step, partial) = (
        span_above(w.env, size)?,
        span_above(w.env, step)?,
        word(w.env, partial)?,
    );
    let rows = match table(w, input, at) {
        Ok(rows) => rows,
        Err(dropped) => {
            proof_decl! { let ghost found = Err::<Vec<Line>, Ended>(dropped); }
            let why = if matches!(dropped, Ended::Row) {
                proof_with! { Ghost(of) }
                hop_dropped(w, origin, at)
            } else {
                dropped
            };
            proof! {
                lemma_beside(
                    *w, at, plan_of(*p), plan_of(**input), hop_beside(of), hop_node(of),
                    found, Err(why));
            }
            return Err(why);
        }
    };
    let held = match origin {
        Some(origin) => term(w, origin, at),
        None => Ok(Value::Time(0)),
    };
    let r = match held {
        Err(why) => Err(why),
        Ok(v) => match one(&v) {
            Value::Time(origin) => {
                let grid = Grid {
                    size,
                    step,
                    origin: *origin,
                    partial,
                };
                proof_with! { Ghost(of) }
                hop_rows(w, time, &rows, grid, (start.as_str(), end.as_str()), at)
            }
            _ => {
                let none: Vec<Line> = Vec::new();
                proof! { assert(lines_of(none@) =~= Seq::empty()); }
                Ok(none)
            }
        },
    };
    proof! {
        assert forall|f: World, s: Sees| is_here(*w, at, f, s) implies agrees(
            *w,
            to_table(r),
            #[trigger] hop_node(of)(lines_of(rows@))(f, s),
        ) by {
            assert(is_here(*w, at, f, s.part(9).part(0)));
            assert(agrees(*w, to_value(held), origin_of(f, of.origin, s.part(9))));
        }
        lemma_beside(
            *w, at, plan_of(*p), plan_of(**input), hop_beside(of), hop_node(of), Ok(rows), r);
    }
    r
}

/// The same, over the rows, on a grid.
#[verus_spec(r =>
    with
        Ghost(of): Ghost<Hops>,
    requires
        all_held(*w, one_term(term_of(*time))),
        of.time == term_of(*time),
        of.names == (names.0@, names.1@),
        forall|f: World, s: Sees| #[trigger] is_here(*w, at, f, s) ==> taken(f.env, of.size)
            == grid.size && taken(f.env, of.step) == grid.step && taken(f.env, of.partial)
            == grid.partial,
    ensures
        rows_give(
            *w,
            at,
            of_hopped(of, grid.origin as int, lines_of(rows@)),
            rows@.len(),
            to_table(r),
        ),
    decreases w.left, *time, 2nat,
)]
fn hop_rows(
    w: &Here<'_>,
    time: &Term,
    rows: &Vec<Line>,
    grid: Grid,
    names: (&str, &str),
    at: Scope<'_>,
) -> Result<Vec<Line>, Ended> {
    let mut out: Vec<Line> = Vec::new();
    let mut i: usize = 0;
    proof_decl! { let ghost each_one = of_hopped(of, grid.origin as int, lines_of(rows@)); }
    proof! {
        lemma_no_rows(*w, at, each_one);
        assert(lines_of(out@) =~= Seq::empty());
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            all_held(*w, one_term(term_of(*time))),
            i <= rows@.len(),
            of.time == term_of(*time),
            of.names == (names.0@, names.1@),
            forall|f: World, s: Sees| #[trigger] is_here(*w, at, f, s) ==> taken(f.env, of.size)
                == grid.size && taken(f.env, of.step) == grid.step && taken(f.env, of.partial)
                == grid.partial,
            each_one == of_hopped(of, grid.origin as int, lines_of(rows@)),
            rows_give(*w, at, each_one, i as nat, Ok(lines_of(out@))),
        decreases rows@.len() - i,
    ))]
    while i < rows.len() {
        let on = Scope {
            row: &rows[i].row,
            ..at
        };
        let found = term(w, time, on);
        proof_decl! { let ghost given = to_value(found); }
        let made = match found {
            Ok(v) => hop_row(&rows[i], &v, grid, w.times, names, w.budget),
            Err(why) => Err(why),
        };
        proof! {
            assert(lines_of(rows@)[i as int] == line_of(rows@[i as int]));
            assert forall|f: World, s: Sees| is_here(*w, at, f, s) implies agrees(
                *w,
                to_table(made),
                #[trigger] each_one(f, s)(i as int),
            ) by {
                let own = s.part(9).part(1).on(i as nat, record_of(*rows@[i as int].row));
                assert(is_here(*w, on, f, own));
                assert(agrees(*w, given, formal::term(f, term_of(*time), own)));
            }
        }
        proof_with! { Ghost(*w), Ghost(at), Ghost(each_one), Ghost(i as nat), Ghost(rows@.len()) }
        rows::add_rows(&mut out, made)?;
        i += 1;
    }
    Ok(out)
}

/// The rows of which a predicate is true.
#[verus_spec(r =>
    requires
        all_held(*w, one_predicate(predicate_of(*p))),
    ensures
        makes(*w, at, filter_node(predicate_of(*p)), lines_of(rows@), r),
    decreases w.left, *p, 5nat,
)]
fn filter(
    w: &Here<'_>,
    p: &Predicate,
    rows: &Vec<Line>,
    at: Scope<'_>,
) -> Result<Vec<Line>, Ended> {
    let mut out: Vec<Line> = Vec::new();
    let mut i: usize = 0;
    proof_decl! { let ghost each_one = of_passing(predicate_of(*p), lines_of(rows@)); }
    proof! {
        lemma_no_rows(*w, at, each_one);
        assert(lines_of(out@) =~= Seq::empty());
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            all_held(*w, one_predicate(predicate_of(*p))),
            i <= rows@.len(),
            each_one == of_passing(predicate_of(*p), lines_of(rows@)),
            rows_give(*w, at, each_one, i as nat, Ok(lines_of(out@))),
        decreases rows@.len() - i,
    ))]
    while i < rows.len() {
        let on = Scope {
            row: &rows[i].row,
            ..at
        };
        let said = pred(w, p, on);
        let mut some: Vec<Line> = Vec::new();
        proof! { assert(lines_of(some@) =~= Seq::empty()); }
        let made = match said {
            Ok(Truth::True) => {
                some.push(same_line(&rows[i]));
                proof! { assert(lines_of(some@) =~= seq![line_of(rows@[i as int])]); }
                Ok(some)
            }
            Ok(_) => Ok(some),
            Err(why) => Err(why),
        };
        proof! {
            assert(lines_of(rows@)[i as int] == line_of(rows@[i as int]));
            assert forall|f: World, s: Sees| is_here(*w, at, f, s) implies agrees(
                *w,
                to_table(made),
                #[trigger] each_one(f, s)(i as int),
            ) by {
                let own = s.part(9).on(i as nat, record_of(*rows@[i as int].row));
                assert(is_here(*w, on, f, own));
                assert(agrees(*w, said, formal::pred(f, predicate_of(*p), own)));
            }
        }
        proof_with! { Ghost(*w), Ghost(at), Ghost(each_one), Ghost(i as nat), Ghost(rows@.len()) }
        rows::add_rows(&mut out, made)?;
        i += 1;
    }
    Ok(out)
}

/// The values of the terms of some columns.
#[verus_spec(r =>
    requires
        all_held(*w, set_terms(columns_of(*set))),
    ensures
        all_give(*w, at, of_sets(columns_of(*set)), set@.len(), to_values(r)),
        r matches Ok(r) ==> r@.len() == set@.len(),
    decreases w.left, *set, 0nat,
)]
pub(crate) fn set_values(
    w: &Here<'_>,
    set: &Vec<(String, Term)>,
    at: Scope<'_>,
) -> Result<Vec<Value>, Ended> {
    let mut out: Vec<Value> = Vec::with_capacity(set.len());
    let mut gone = false;
    let mut i: usize = 0;
    proof_decl! { let ghost each_one = of_sets(columns_of(*set)); }
    proof! {
        lemma_none(*w, at, each_one);
        assert(values_of(out) =~= Seq::empty());
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            all_held(*w, set_terms(columns_of(*set))),
            i <= set@.len(),
            !gone ==> out@.len() == i,
            each_one == of_sets(columns_of(*set)),
            all_give(*w, at, each_one, i as nat, if gone { Err(Ended::Row) } else { Ok(values_of(out)) }),
        decreases set@.len() - i,
    ))]
    while i < set.len() {
        proof! { broadcast use lemma_each_column; }
        let made = term(w, &set[i].1, at);
        proof! {
            assert(columns_of(*set)[i as int] == (set@[i as int].0@, term_of(set@[i as int].1)));
            assert forall|f: World, s: Sees| is_here(*w, at, f, s) implies agrees(
                *w,
                to_value(made),
                #[trigger] each_one(f, s)(i as int),
            ) by {
                assert(is_here(*w, at, f, s.part(i as nat)));
            }
            assert(gives(*w, at, each_one, i as int, to_value(made)));
        }
        match made {
            Ok(v) => {
                proof! { lemma_next(*w, at, each_one, i as nat, if gone { Err(Ended::Row) } else { Ok(values_of(out)) }, Ok(value_of(v))); }
                proof_decl! { let ghost before = values_of(out); }
                out.push(v);
                proof! { assert(values_of(out) =~= before.push(value_of(v))); }
            }
            Err(Ended::Row) => {
                proof! {
                    lemma_next(*w, at, each_one, i as nat, if gone { Err(Ended::Row) } else { Ok(values_of(out)) }, Err(Ended::Row));
                }
                gone = true;
            }
            Err(why) => {
                proof! { lemma_stops(*w, at, each_one, i as nat, set@.len(), if gone { Err(Ended::Row) } else { Ok(values_of(out)) }, why); }
                return Err(why);
            }
        }
        i += 1;
    }
    if gone {
        return Err(Ended::Row);
    }
    Ok(out)
}

/// The names of the columns set.
#[verus_spec(r =>
    ensures
        r@.len() == set@.len(),
        names_of(r) == heads(columns_of(*set)),
)]
pub(crate) fn names_set(set: &Vec<(String, Term)>) -> Vec<String> {
    let mut out: Vec<String> = Vec::with_capacity(set.len());
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= set@.len(),
            out@.len() == i,
            forall|k: int| 0 <= k < i ==> (#[trigger] out@[k])@ == set@[k].0@,
        decreases set@.len() - i,
    ))]
    while i < set.len() {
        out.push(set[i].0.clone());
        i += 1;
    }
    proof! { assert(names_of(out) =~= heads(columns_of(*set))); }
    out
}

/// "Each row with the new columns."
#[verus_spec(r =>
    requires
        all_held(*w, set_terms(columns_of(*set))),
    ensures
        makes(
            *w,
            at,
            map_node(columns_of(*set), naming_if(*keep), naming_of(*drop)),
            lines_of(rows@),
            r,
        ),
    decreases w.left, *set, 1nat,
)]
fn map(
    w: &Here<'_>,
    set: &Vec<(String, Term)>,
    keep: &Option<Naming>,
    drop: &Naming,
    rows: &Vec<Line>,
    at: Scope<'_>,
) -> Result<Vec<Line>, Ended> {
    let names = names_set(set);
    let mut out: Vec<Line> = Vec::with_capacity(rows.len());
    let mut i: usize = 0;
    proof_decl! {
        let ghost of = columns_of(*set);
        let ghost each_one = of_mapped(of, naming_if(*keep), naming_of(*drop), lines_of(rows@));
    }
    proof! {
        lemma_no_rows(*w, at, each_one);
        assert(lines_of(out@) =~= Seq::empty());
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            all_held(*w, set_terms(columns_of(*set))),
            i <= rows@.len(),
            names@.len() == set@.len(),
            names_of(names) == heads(of),
            of == columns_of(*set),
            each_one == of_mapped(of, naming_if(*keep), naming_of(*drop), lines_of(rows@)),
            rows_give(*w, at, each_one, i as nat, Ok(lines_of(out@))),
        decreases rows@.len() - i,
    ))]
    while i < rows.len() {
        let on = Scope {
            row: &rows[i].row,
            ..at
        };
        choose_columns(w.budget, &rows[i].row, keep, drop, &names)?;
        let found = set_values(w, set, on);
        proof_decl! { let ghost given = to_values(found); }
        let made = match found {
            Ok(values) => {
                let mut row = stay(&rows[i].row, keep, drop);
                lay(&mut row, &names, &values);
                let mut some: Vec<Line> = Vec::new();
                let behind = rows[i].behind.again();
                some.push(Line::new(row, behind));
                proof! { assert(lines_of(some@) =~= seq![line_of(some@[0])]); }
                Ok(some)
            }
            Err(why) => Err(why),
        };
        proof! {
            assert(lines_of(rows@)[i as int] == line_of(rows@[i as int]));
            assert forall|f: World, s: Sees| is_here(*w, at, f, s) implies agrees(
                *w,
                to_table(made),
                #[trigger] each_one(f, s)(i as int),
            ) by {
                let own = s.part(9).on(i as nat, record_of(*rows@[i as int].row));
                assert(is_here(*w, on, f, own));
                assert(of_sets(of)(f, own) == nth_set(f, of, own));
                assert(agrees(*w, given, each(set@.len(), of_sets(of)(f, own))));
            }
        }
        proof_with! { Ghost(*w), Ghost(at), Ghost(each_one), Ghost(i as nat), Ghost(rows@.len()) }
        rows::add_rows(&mut out, made)?;
        i += 1;
    }
    Ok(out)
}

/// "The rows written."
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    requires
        all_held(*w, plan(plan_of(*p))),
        p is Values,
    ensures
        is_table(*w, at, plan_of(*p), r),
    decreases w.left, *p, 0nat,
)]
fn values(w: &Here<'_>, p: &Plan, at: Scope<'_>) -> Result<Vec<Line>, Ended> {
    let Plan::Values { columns, rows } = p else {
        return Err(Ended::Lacks(Lacks::Module));
    };
    let mut out: Vec<Line> = Vec::with_capacity(rows.len());
    let mut i: usize = 0;
    proof_decl! { let ghost each_one = of_laid(names_of(*columns), rows_of(*rows)); }
    proof! {
        lemma_no_rows(*w, at, each_one);
        assert(lines_of(out@) =~= Seq::empty());
        assert forall|f: World, s: Sees| is_here(*w, at, f, s) implies #[trigger] formal::table(
            f,
            plan_of(*p),
            s,
        ) == opentide_semantics::env::each_row(rows@.len(), each_one(f, s)) by {
            values_is(f, plan_of(*p), s);
            lemma_written(f, names_of(*columns), rows_of(*rows), s.part(9));
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            all_held(*w, plan(plan_of(*p))),
            i <= rows@.len(),
            *p == (Plan::Values { columns: *columns, rows: *rows }),
            each_one == of_laid(names_of(*columns), rows_of(*rows)),
            rows_give(*w, at, each_one, i as nat, Ok(lines_of(out@))),
            forall|f: World, s: Sees| is_here(*w, at, f, s) ==> #[trigger] formal::table(
                f,
                plan_of(*p),
                s,
            ) == opentide_semantics::env::each_row(rows@.len(), each_one(f, s)),
        decreases rows@.len() - i,
    ))]
    while i < rows.len() {
        proof! {
            // A row of the node has as many terms as there are columns.
            let m = module_of(*w.module);
            lemma_plan(m, *p);
            reveal(rows_well);
            assert(rows_of(*rows)[i as int] == terms_of(rows@[i as int]));
            lemma_each_row(m, *rows, i as int);
        }
        if rows[i].len() != columns.len() {
            return Err(Ended::Lacks(Lacks::Module));
        }
        let found = terms(w, &rows[i], at);
        proof_decl! { let ghost given = to_values(found); }
        let made = match found {
            Ok(values) => {
                let mut row: Row = Vec::new();
                proof! { assert(record_of(row) =~= Seq::empty()); }
                lay(&mut row, columns, &values);
                let mut some: Vec<Line> = Vec::new();
                let behind = Behind::none();
                proof! { assert(behind.ids() == Set::<Text>::empty()); }
                some.push(Line::new(row, behind));
                proof! { assert(lines_of(some@) =~= seq![line_of(some@[0])]); }
                Ok(some)
            }
            Err(why) => Err(why),
        };
        proof! {
            assert(rows_of(*rows)[i as int] == terms_of(rows@[i as int]));
            assert forall|f: World, s: Sees| is_here(*w, at, f, s) implies agrees(
                *w,
                to_table(made),
                #[trigger] each_one(f, s)(i as int),
            ) by {
                let own = s.part(9).part(i as nat);
                assert(is_here(*w, at, f, own));
                assert(agrees(
                    *w,
                    given,
                    each(rows@[i as int]@.len(), of_terms(terms_of(rows@[i as int]))(f, own)),
                ));
            }
        }
        proof_with! { Ghost(*w), Ghost(at), Ghost(each_one), Ghost(i as nat), Ghost(rows@.len()) }
        rows::add_rows(&mut out, made)?;
        i += 1;
    }
    Ok(out)
}

/// The tables of some plans.
#[verus_spec(r =>
    requires
        all_held(*w, plans_under(plans_of(*xs), Seq::empty())),
    ensures
        all_give(*w, at, of_plans(plans_of(*xs)), xs@.len(), to_tables(r)),
    decreases w.left, *xs,
)]
pub(crate) fn tables(w: &Here<'_>, xs: &Vec<Plan>, at: Scope<'_>) -> Result<Vec<Vec<Line>>, Ended> {
    let mut out: Vec<Vec<Line>> = Vec::with_capacity(xs.len());
    let mut gone = false;
    let mut i: usize = 0;
    proof_decl! { let ghost each_one = of_plans(plans_of(*xs)); }
    proof! {
        lemma_none(*w, at, each_one);
        assert(tables_of(out@) =~= Seq::empty());
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            all_held(*w, plans_under(plans_of(*xs), Seq::empty())),
            i <= xs@.len(),
            each_one == of_plans(plans_of(*xs)),
            all_give(*w, at, each_one, i as nat, if gone { Err(Ended::Row) } else { Ok(tables_of(out@)) }),
        decreases xs@.len() - i,
    ))]
    while i < xs.len() {
        proof! { broadcast use lemma_each_plan; }
        let made = table(w, &xs[i], at);
        proof! {
            assert(plans_of(*xs)[i as int] == plan_of(xs@[i as int]));
            assert forall|f: World, s: Sees| is_here(*w, at, f, s) implies agrees(
                *w,
                to_table(made),
                #[trigger] each_one(f, s)(i as int),
            ) by {
                assert(is_here(*w, at, f, s.part(i as nat)));
            }
            assert(gives(*w, at, each_one, i as int, to_table(made)));
        }
        match made {
            Ok(v) => {
                proof! { lemma_next(*w, at, each_one, i as nat, if gone { Err(Ended::Row) } else { Ok(tables_of(out@)) }, Ok(lines_of(v@))); }
                proof_decl! { let ghost before = out@; }
                out.push(v);
                proof! { assert(tables_of(out@) =~= tables_of(before).push(lines_of(v@))); }
            }
            Err(Ended::Row) => {
                proof! {
                    lemma_next(*w, at, each_one, i as nat, if gone { Err(Ended::Row) } else { Ok(tables_of(out@)) }, Err(Ended::Row));
                }
                gone = true;
            }
            Err(why) => {
                proof! { lemma_stops(*w, at, each_one, i as nat, xs@.len(), if gone { Err(Ended::Row) } else { Ok(tables_of(out@)) }, why); }
                return Err(why);
            }
        }
        i += 1;
    }
    if gone {
        return Err(Ended::Row);
    }
    Ok(out)
}

verus! {

/// The rows of the input with this number, with the tag.
spec fn tagged(rows: Table, i: int, tag: Option<Text>) -> Table {
    rows.map_values(
        |t: Tuple|
            match tag {
                Some(name) => Tuple {
                    row: opentide_semantics::value::with(t.row, name, Means::Int(i)),
                    ..t
                },
                None => t,
            },
    )
}

/// A `union` is the tables with their tags, one after the other.
proof fn lemma_union_is(of: Seq<Table>, tag: Option<Text>)
    ensures
        nodes::union(of, tag) == Seq::new(of.len(), |i: int| tagged(of[i], i, tag)).flatten(),
{
    reveal(nodes::union);
    let direct = Seq::new(
        of.len(),
        |i: int|
            of[i].map_values(
                |t: Tuple|
                    match tag {
                        Some(name) => Tuple {
                            row: opentide_semantics::value::with(t.row, name, Means::Int(i)),
                            ..t
                        },
                        None => t,
                    },
            ),
    );
    assert forall|i: int| 0 <= i < of.len() implies #[trigger] direct[i] == tagged(
        of[i],
        i,
        tag,
    ) by {
        assert(direct[i] =~= tagged(of[i], i, tag));
    }
    assert(direct =~= Seq::new(of.len(), |i: int| tagged(of[i], i, tag)));
}

/// A `union` of one table more.
proof fn lemma_union(of: Seq<Table>, last: Table, tag: Option<Text>)
    ensures
        nodes::union(of.push(last), tag) == nodes::union(of, tag) + tagged(
            last,
            of.len() as int,
            tag,
        ),
{
    let parts = Seq::new(of.len(), |i: int| tagged(of[i], i, tag));
    let more = Seq::new(of.len() + 1, |i: int| tagged(of.push(last)[i], i, tag));
    assert(more =~= parts.push(tagged(last, of.len() as int, tag)));
    lemma_union_is(of, tag);
    lemma_union_is(of.push(last), tag);
    crate::members::lemma_one_more(parts, tagged(last, of.len() as int, tag));
}

} // verus!

/// "Every row of every input; the tag column holds the input's number."
#[verus_spec(r =>
    ensures
        match r {
            Ok(r) => lines_of(r@) == nodes::union(tables_of(of@), tag_of(*tag)),
            Err(why) => why == Ended::Lacks(Lacks::Range),
        },
)]
fn union(of: &Vec<Vec<Line>>, tag: &Option<String>) -> Result<Vec<Line>, Ended> {
    let mut out: Vec<Line> = Vec::new();
    let mut i: usize = 0;
    proof_decl! { let ghost all = tables_of(of@); }
    proof! {
        reveal(nodes::union);
        assert(nodes::union(all.take(0), tag_of(*tag)) =~= Seq::empty());
        assert(lines_of(out@) =~= Seq::empty());
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            all == tables_of(of@),
            lines_of(out@) == nodes::union(all.take(i as int), tag_of(*tag)),
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        proof! {
            assert(all.take(i + 1) =~= all.take(i as int).push(all[i as int]));
            lemma_union(all.take(i as int), all[i as int], tag_of(*tag));
        }
        let Ok(nth) = i64::try_from(i) else {
            return Err(Ended::Lacks(Lacks::Range));
        };
        let mut more = tag_rows(&of[i], nth, tag);
        proof! { assert(lines_of(out@ + more@) =~= lines_of(out@) + lines_of(more@)); }
        out.append(&mut more);
        i += 1;
    }
    proof! { assert(all.take(i as int) =~= all); }
    Ok(out)
}

/// The rows of one input, with its number.
#[verus_spec(r =>
    ensures
        lines_of(r@) == tagged(lines_of(rows@), nth as int, tag_of(*tag)),
)]
fn tag_rows(rows: &Vec<Line>, nth: i64, tag: &Option<String>) -> Vec<Line> {
    let mut out: Vec<Line> = Vec::with_capacity(rows.len());
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= rows@.len(),
            out@.len() == i,
            forall|k: int| 0 <= k < i ==> line_of(#[trigger] out@[k]) == tagged(
                lines_of(rows@),
                nth as int,
                tag_of(*tag),
            )[k],
        decreases rows@.len() - i,
    ))]
    while i < rows.len() {
        let one = &rows[i];
        out.push(match tag {
            Some(name) => {
                let mut row = map_again(&one.row);
                set(&mut row, name.clone(), Value::Int(nth));
                Line::new(row, one.behind.again())
            }
            None => same_line(one),
        });
        i += 1;
    }
    proof! { assert(lines_of(out@) =~= tagged(lines_of(rows@), nth as int, tag_of(*tag))); }
    out
}
