//! `apply`: "for each input row, the inner plan's rows with that row's
//! parameters, joined to the row" (specs/mir.md, "Plans").

#[cfg(verus_keep_ghost)]
use crate::held::{all_held, lemma_opens, lemma_plan};
#[cfg(verus_keep_ghost)]
use opentide_semantics::part::{Part, plan};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{
    Crumb, Env, Fate, Scope as Sees, Site, Stop, Table, Tuple, each_row, picked, shuffled, taken_if,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::equation::{apply_is, giving};
#[cfg(verus_keep_ghost)]
use opentide_semantics::formed::extends;
#[cfg(verus_keep_ghost)]
use opentide_semantics::keys::{all_rows, set as formal_set};
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{World, sets, table as formal_table};
#[cfg(verus_keep_ghost)]
use opentide_semantics::nodes::{self, merged as formal_merged};
#[cfg(verus_keep_ghost)]
use opentide_semantics::reading::each_row_same;
use opentide_semantics::words::PastApply;

use crate::budget::Budget;
#[cfg(verus_keep_ghost)]
use crate::family::{Family, agrees, gives, is_here};
use crate::given::{Ended, Lacks, Row};
#[cfg(verus_keep_ghost)]
use crate::given::{given_by, lemma_open_both};
use crate::merging::merged;
use crate::module::Plan;
#[cfg(verus_keep_ghost)]
use crate::option::{chosen_if, limit_of_if};
use crate::option::{limit_if, word_if};
#[cfg(verus_keep_ghost)]
use crate::picks::numbers_of;
use crate::picks::{numbers, order};
use crate::plans::table;
#[cfg(verus_keep_ghost)]
use crate::plans::{Node, is_node, is_table, lemma_node, makes};
use crate::rows;
#[cfg(verus_keep_ghost)]
use crate::rows::{lemma_no_rows, rows_give, to_table};
#[cfg(verus_keep_ghost)]
use crate::scope::bound_of;
use crate::scope::{Bound, Here, Scope};
use crate::size::{hold_line, hold_lines};
use crate::stirred::row_set;
#[cfg(verus_keep_ghost)]
use crate::stirred::to_row;
use crate::table::{Line, same_line};
#[cfg(verus_keep_ghost)]
use crate::table::{line_of, lines_of};
#[cfg(verus_keep_ghost)]
use crate::value::record_of;
#[cfg(verus_keep_ghost)]
use crate::view::{columns_of, module_of, plan_of};

verus! {

/// A row with each row the inner plan gave for it.
spec fn joined_to(t: Tuple, found: Table) -> Table {
    found.map_values(
        |r: Tuple| Tuple { row: formal_merged(t.row, r.row), behind: t.behind.union(r.behind) },
    )
}

/// What the inner plan makes of a row.
spec fn applied(f: World, p: Plan, t: Tuple, n: int, s: Sees) -> Fate<Table> {
    match p {
        Plan::Apply { params, plan, left, .. } => {
            let here = s.on(n as nat, t.row);
            match formal_set(Seq::empty(), sets(f, columns_of(params)), here.part(0)) {
                Err(stop) => Err(stop),
                Ok(given) => match formal_table(
                    f,
                    plan_of(*plan),
                    Sees { row: Seq::empty(), ..here.part(1).given(given) },
                ) {
                    Err(stop) => Err(stop),
                    Ok(found) => Ok(
                        if found.len() == 0 && left {
                            seq![t]
                        } else {
                            joined_to(t, found)
                        },
                    ),
                },
            }
        },
        _ => arbitrary(),
    }
}

/// That of the rows with these numbers.
spec fn of_applied(p: Plan, table: Table, turns: Seq<int>) -> Family<Table> {
    |f: World, s: Sees| |k: int| applied(f, p, table[turns[k]], turns[k], s)
}

/// Whether there are more rows than it runs for.
spec fn is_past(max: Option<nat>, n: nat) -> bool {
    max matches Some(most) && most < n
}

/// The rows it runs for, in turn.
spec fn in_turn(e: Env, table: Table, max: Option<nat>, site: Site) -> Seq<int> {
    if is_past(max, table.len()) {
        shuffled(e, site, all_rows(table)).take(max->0 as int)
    } else {
        all_rows(table)
    }
}

/// `apply`.
spec fn apply_node(p: Plan) -> Node {
    |rows: Table|
        |f: World, s: Sees|
            match p {
                Plan::Apply { params, plan, left, max, past, .. } => nodes::apply(
                    f.env,
                    rows,
                    sets(f, columns_of(params)),
                    giving(f, plan_of(*plan)),
                    left,
                    taken_if(f.env, limit_of_if(max)),
                    taken_if(f.env, chosen_if(past)),
                    s.part(9),
                ),
                _ => arbitrary(),
            }
}

/// It is one.
#[verifier::spinoff_prover]
proof fn lemma_apply_node(w: Here, at: Scope, p: Plan)
    ensures
        p matches Plan::Apply { input, .. } ==> is_node(
            w,
            at,
            plan_of(p),
            plan_of(*input),
            apply_node(p),
        ),
{
    if let Plan::Apply { input, .. } = p {
        assert forall|f: World, s: Sees| is_here(w, at, f, s) implies #[trigger] formal_table(
            f,
            plan_of(p),
            s,
        ) == match formal_table(f, plan_of(*input), s.part(0)) {
            Err(stop) => Err(stop),
            Ok(rows) => apply_node(p)(rows)(f, s),
        } by {
            apply_is(f, plan_of(p), s);
        }
    }
}

/// Its rows, row by row.
#[verifier::spinoff_prover]
proof fn lemma_apply(f: World, p: Plan, table: Table, s: Sees)
    ensures
        p matches Plan::Apply { max, past, .. } ==> ({
            let most = taken_if(f.env, limit_of_if(max));
            let turns = in_turn(f.env, table, most, s.part(9).site.at(Crumb::Part(0)));
            apply_node(p)(table)(f, s) == if is_past(most, table.len()) && taken_if(
                f.env,
                chosen_if(past),
            ) == Some(PastApply::Fail) {
                Err(Stop::Run)
            } else {
                each_row(turns.len(), of_applied(p, table, turns)(f, s.part(9)))
            }
        }),
{
    reveal(nodes::apply);
    broadcast use each_row_same;

    if let Plan::Apply { params, plan, left, max, past, .. } = p {
        let at = s.part(9);
        let most = taken_if(f.env, limit_of_if(max));
        let rows = in_turn(f.env, table, most, at.site.at(Crumb::Part(0)));
        let params = sets(f, columns_of(params));
        let inner = giving(f, plan_of(*plan));
        let theirs = |k: int|
            {
                let t = table[rows[k]];
                let here = at.on(rows[k] as nat, t.row);
                match formal_set(Seq::empty(), params, here.part(0)) {
                    Err(stop) => Err(stop),
                    Ok(given) => match inner(
                        Sees { row: Seq::empty(), ..here.part(1).given(given) },
                    ) {
                        Err(stop) => Err(stop),
                        Ok(found) => Ok(
                            if found.len() == 0 && left {
                                seq![t]
                            } else {
                                found.map_values(
                                    |r: Tuple|
                                        Tuple {
                                            row: formal_merged(t.row, r.row),
                                            behind: t.behind.union(r.behind),
                                        },
                                )
                            },
                        ),
                    },
                }
            };
        let ours = of_applied(p, table, rows)(f, at);
        assert forall|k: int| 0 <= k < rows.len() implies #[trigger] theirs(k) == ours(k) by {}
        assert(each_row(rows.len(), theirs) == each_row(rows.len(), ours));
    }
}

} // verus!

/// A row with each row the inner plan gave for it.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    ensures
        match r {
            Ok(r) => lines_of(r@) == joined_to(line_of(*line), lines_of(found@)),
            Err(why) => why == Ended::Lacks(Lacks::Budget),
        },
)]
fn all_joined(line: &Line, found: &Vec<Line>, budget: &Budget) -> Result<Vec<Line>, Ended> {
    let mut out: Vec<Line> = Vec::with_capacity(found.len());
    let mut i: usize = 0;
    proof_decl! { let ghost all = joined_to(line_of(*line), lines_of(found@)); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= found@.len(),
            out@.len() == i,
            all == joined_to(line_of(*line), lines_of(found@)),
            forall|k: int| 0 <= k < i ==> line_of(#[trigger] out@[k]) == all[k],
        decreases found@.len() - i,
    ))]
    while i < found.len() {
        proof! { assert(lines_of(found@)[i as int] == line_of(found@[i as int])); }
        let behind = line.behind.with(&found[i].behind, budget)?;
        out.push(Line {
            row: merged(&line.row, &found[i].row),
            behind,
        });
        i += 1;
    }
    proof! { assert(lines_of(out@) =~= all); }
    Ok(out)
}

/// What the inner plan makes of a row.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    requires
        all_held(*w, plan(plan_of(*p))),
        p is Apply,
    ensures
        forall|f: World, s: Sees, n: int| is_here(*w, at, f, s) ==> agrees(
            *w,
            to_table(r),
            #[trigger] applied(f, *p, line_of(*line), n, s),
        ),
    decreases w.left, *p, 1nat,
)]
#[expect(clippy::vec_init_then_push, reason = "`vec!` has no specification")]
fn apply_row(w: &Here<'_>, p: &Plan, line: &Line, at: Scope<'_>) -> Result<Vec<Line>, Ended> {
    let Plan::Apply {
        params, plan, left, ..
    } = p
    else {
        return Err(Ended::Lacks(Lacks::Module));
    };
    proof! { lemma_plan(module_of(*w.module), *p); }
    let on = Scope {
        row: &line.row,
        ..at
    };
    let empty: Row = Vec::new();
    let given = row_set(w, &empty, params, on);
    proof_decl! { let ghost first = to_row(given); }
    proof! {
        assert(record_of(empty) =~= Seq::empty());
        assert forall|f: World, s: Sees, n: int|
            #![trigger is_here(*w, at, f, s), s.on(n as nat, record_of(line.row))]
            is_here(*w, at, f, s) implies agrees(
            *w,
            first,
            formal_set(
                Seq::empty(),
                sets(f, columns_of(*params)),
                s.on(n as nat, record_of(line.row)).part(0),
            ),
        ) by {
            assert(is_here(*w, on, f, s.on(n as nat, record_of(line.row)).part(0)));
        }
    }
    let given = given?;
    let bound = Bound::All(at.params, &given);
    let inside = Scope {
        row: &empty,
        params: &bound,
        ..at
    };
    let found = table(w, plan, inside);
    proof_decl! { let ghost then = to_table(found); }
    proof! {
        assert forall|f: World, s: Sees, n: int|
            #![trigger is_here(*w, at, f, s), s.on(n as nat, record_of(line.row))]
            is_here(*w, at, f, s) implies agrees(
            *w,
            then,
            formal_table(
                f,
                plan_of(**plan),
                Sees {
                    row: Seq::empty(),
                    ..s.on(n as nat, record_of(line.row)).part(1).given(
                        record_of(given),
                    )
                },
            ),
        ) by {
            let own = Sees {
                row: Seq::empty(),
                ..s.on(n as nat, record_of(line.row)).part(1).given(record_of(given))
            };
            assert(own.params == bound_of(bound));
            assert(is_here(*w, inside, f, own));
        }
    }
    let found = found?;
    proof! { assert(lines_of(found@).len() == found@.len()); }
    if found.is_empty() && *left {
        let mut out: Vec<Line> = Vec::new();
        out.push(same_line(line));
        proof! { assert(lines_of(out@) =~= seq![line_of(*line)]); }
        return Ok(out);
    }
    hold_line(w.budget, line, found.len())?;
    hold_lines(w.budget, &found)?;
    all_joined(line, &found, w.budget)
}

/// What the inner plan makes of the rows with these numbers.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    requires
        all_held(*w, plan(plan_of(*p))),
        p is Apply,
        forall|k: int| 0 <= k < turns@.len() ==> #[trigger] turns@[k] < rows@.len(),
    ensures
        rows_give(
            *w,
            at,
            of_applied(*p, lines_of(rows@), numbers_of(turns@)),
            turns@.len(),
            to_table(r),
        ),
    decreases w.left, *p, 2nat,
)]
fn apply_rows(
    w: &Here<'_>,
    p: &Plan,
    rows: &Vec<Line>,
    turns: &Vec<usize>,
    at: Scope<'_>,
) -> Result<Vec<Line>, Ended> {
    let mut out: Vec<Line> = Vec::new();
    let mut i: usize = 0;
    proof_decl! {
        let ghost lines = lines_of(rows@);
        let ghost each_one = of_applied(*p, lines, numbers_of(turns@));
        let ghost n = turns@.len();
    }
    proof! {
        lemma_no_rows(*w, at, each_one);
        assert(lines_of(out@) =~= Seq::empty());
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            all_held(*w, plan(plan_of(*p))),
            i <= turns@.len(),
            n == turns@.len(),
            p is Apply,
            forall|k: int| 0 <= k < turns@.len() ==> #[trigger] turns@[k] < rows@.len(),
            lines == lines_of(rows@),
            each_one == of_applied(*p, lines, numbers_of(turns@)),
            rows_give(*w, at, each_one, i as nat, Ok(lines_of(out@))),
        decreases turns@.len() - i,
    ))]
    while i < turns.len() {
        let turn = turns[i];
        let made = apply_row(w, p, &rows[turn], at);
        proof! {
            assert(numbers_of(turns@)[i as int] == turn as int);
            assert(lines[turn as int] == line_of(rows@[turn as int]));
            assert forall|f: World, s: Sees| is_here(*w, at, f, s) implies agrees(
                *w,
                to_table(made),
                #[trigger] each_one(f, s)(i as int),
            ) by {
                assert(each_one(f, s)(i as int) == applied(
                    f, *p, line_of(rows@[turn as int]), turn as int, s));
            }
            assert(gives(*w, at, each_one, i as int, to_table(made)));
        }
        proof_with! { Ghost(*w), Ghost(at), Ghost(each_one), Ghost(i as nat), Ghost(n) }
        rows::add_rows(&mut out, made)?;
        i += 1;
    }
    Ok(out)
}

/// The same, over the rows of the input.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    requires
        all_held(*w, plan(plan_of(*p))),
        p is Apply,
    ensures
        makes(*w, at, apply_node(*p), lines_of(rows@), r),
    decreases w.left, *p, 3nat,
)]
fn apply_made(w: &Here<'_>, p: &Plan, rows: &Vec<Line>, at: Scope<'_>) -> Result<Vec<Line>, Ended> {
    let Plan::Apply { max, past, .. } = p else {
        return Err(Ended::Lacks(Lacks::Module));
    };
    proof! {
        lemma_opens(*w, Part::Plan(plan_of(*p)), Seq::empty());
        broadcast use lemma_open_both;
    }
    let max = limit_if(w.env, max)?;
    let past: Option<PastApply> = word_if(w.env, past)?;
    let over = match max {
        Some(most) => most < rows.len() as u64,
        None => false,
    };
    proof_decl! {
        let ghost table = lines_of(rows@);
        let ghost most = match max {
            Some(most) => Some(most as nat),
            None => None,
        };
    }
    proof! {
        assert forall|f: World, s: Sees| #[trigger] is_here(*w, at, f, s) implies extends(
            f.env,
            given_by(*w.env),
        ) by {}
    }
    if over && matches!(past, Some(PastApply::Fail)) {
        proof! {
            assert forall|f: World, s: Sees| is_here(*w, at, f, s) implies agrees(
                *w,
                Err(Ended::Run),
                #[trigger] apply_node(*p)(table)(f, s),
            ) by {
                lemma_apply(f, *p, table, s);
            }
        }
        return Err(Ended::Run);
    }
    let turns = if over {
        let mut turns = order(w.env, rows.len())?;
        #[expect(clippy::cast_possible_truncation, reason = "it is below a length")]
        if let Some(most) = max {
            turns.truncate(most as usize);
        }
        turns
    } else {
        let all = numbers(rows.len());
        proof! {
            assert(numbers_of(all@).len() == rows@.len());
            assert forall|k: int| 0 <= k < all@.len() implies #[trigger] all@[k] < rows@.len() by {
                assert(numbers_of(all@)[k] == all@[k] as int);
            }
        }
        all
    };
    proof! {
        assert forall|f: World, s: Sees| #[trigger] is_here(*w, at, f, s) implies numbers_of(turns@)
            == in_turn(f.env, table, most, s.part(9).site.at(Crumb::Part(0))) by {
            let site = s.part(9).site.at(Crumb::Part(0));
            assert(numbers_of(turns@) =~= in_turn(f.env, table, most, site));
        }
    }
    let r = apply_rows(w, p, rows, &turns, at);
    proof! {
        assert forall|f: World, s: Sees| is_here(*w, at, f, s) implies agrees(
            *w,
            to_table(r),
            #[trigger] apply_node(*p)(table)(f, s),
        ) by {
            lemma_apply(f, *p, table, s);
            assert(is_here(*w, at, f, s.part(9)));
            assert(agrees(
                *w,
                to_table(r),
                each_row(
                    turns@.len(),
                    of_applied(*p, table, numbers_of(turns@))(f, s.part(9)),
                ),
            ));
        }
    }
    r
}

/// "For each input row, the inner plan's rows with that row's parameters."
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    requires
        all_held(*w, plan(plan_of(*p))),
        p is Apply,
    ensures
        is_table(*w, at, plan_of(*p), r),
    decreases w.left, *p, 4nat,
)]
pub(crate) fn apply(w: &Here<'_>, p: &Plan, at: Scope<'_>) -> Result<Vec<Line>, Ended> {
    let Plan::Apply { input, .. } = p else {
        return Err(Ended::Lacks(Lacks::Module));
    };
    proof! { lemma_plan(module_of(*w.module), *p); }
    proof! { lemma_apply_node(*w, at, *p); }
    let rows = match table(w, input, at) {
        Ok(rows) => rows,
        Err(why) => {
            proof! {
                lemma_node(
                    *w, at, plan_of(*p), plan_of(**input), apply_node(*p), Err(why), Err(why));
            }
            return Err(why);
        }
    };
    let r = apply_made(w, p, &rows, at);
    proof! {
        lemma_node(*w, at, plan_of(*p), plan_of(**input), apply_node(*p), Ok(rows), r);
    }
    r
}
