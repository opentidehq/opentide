//! `box`: "a part whose answer nobody can compute from the query"
//! (specs/mir.md, "Boxes").

#[cfg(verus_keep_ghost)]
use crate::held::{all_held, lemma_both, lemma_box_asked, lemma_plan};
#[cfg(verus_keep_ghost)]
use opentide_semantics::part::{Part, call_parts, each_argument, one_predicate, plan};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Ask, Reply, Scope as Sees, Table, Tuple, behind, each};
#[cfg(verus_keep_ghost)]
use opentide_semantics::equation::box_is;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{
    World, added, answered, arguments as formal_arguments, columns_of, kept_of_answer,
    present_rows, reply, said_of_all, said_of_one, some_row_has, table as formal_table,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::spelled::lemma_arguments;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value as Means, one as formal_one, over, value_at};
use opentide_semantics::words::BoxRows;

use crate::behind::{Behind, Union};
use crate::budget::Budget;
use crate::columns::{find, own_value};
use crate::constant::set;
#[cfg(verus_keep_ghost)]
use crate::family::{Family, agrees, all_give, gives, is_here};
use crate::given::{Ended, Lacks, Row};
#[cfg(verus_keep_ghost)]
use crate::given::{asks_box, given_by};
use crate::keyed::{again, map_again, one};
use crate::members::elements;
use crate::module::{Opaque, Plan};
#[cfg(verus_keep_ghost)]
use crate::occurred::lemma_filtered_same;
use crate::plans::tables;
#[cfg(verus_keep_ghost)]
use crate::plans::{after_dropped, is_table, lemma_tables, tables_of, to_tables};
use crate::read::characters;
use crate::rows;
#[cfg(verus_keep_ghost)]
use crate::rows::{lemma_no_rows, rows_give, to_table};
use crate::scope::{Here, Scope};
use crate::table::{Line, listed};
#[cfg(verus_keep_ghost)]
use crate::table::{ids_of, line_of, lines_of, names_if};
use crate::terms::arguments;
#[cfg(verus_keep_ghost)]
use crate::terms::{of_arguments, to_values};
use crate::value::Value;
#[cfg(verus_keep_ghost)]
use crate::value::{record_of, value_of, values_of};
#[cfg(verus_keep_ghost)]
use crate::view::{arguments_of, module_of, names_of, opaque_of, plan_of, plans_of};

verus! {

/// What a box makes of each row of its input.
spec fn of_each(
    call: means::Opaque,
    inputs: Seq<Table>,
    may_drop: bool,
    names: Option<Seq<Text>>,
) -> Family<Table> {
    |f: World, s: Sees|
        |i: int|
            {
                let t = inputs[0][i];
                let here = s.part(9).on(i as nat, t.row);
                match formal_arguments(f, call.args, here) {
                    Err(stop) => Err(stop),
                    Ok(args) => said_of_one(
                        reply(f.env, Ask { call, args, inputs, site: here.site }),
                        may_drop,
                        names,
                        t,
                    ),
                }
            }
}

/// The table of a box that answers row by row.
#[verifier::spinoff_prover]
proof fn lemma_each_row(
    f: World,
    call: means::Opaque,
    inputs: Seq<Table>,
    rows: BoxRows,
    names: Option<Seq<Text>>,
    s: Sees,
)
    requires
        !(rows is Any),
        inputs.len() > 0,
    ensures
        answered(f, call, inputs, rows, names, s.part(9)) == opentide_semantics::env::each_row(
            inputs[0].len(),
            of_each(call, inputs, rows is Some, names)(f, s),
        ),
{
    reveal(answered);
    let at = s.part(9);
    let theirs = |i: int|
        {
            let t = inputs[0][i];
            let here = at.on(i as nat, t.row);
            match formal_arguments(f, call.args, here) {
                Err(stop) => Err(stop),
                Ok(args) => said_of_one(
                    reply(f.env, Ask { call, args, inputs, site: here.site }),
                    rows is Some,
                    names,
                    t,
                ),
            }
        };
    assert(theirs =~= of_each(call, inputs, rows is Some, names)(f, s));
}

/// A box that is given an answer replies with it.
proof fn lemma_reply(w: Here, f: World, ask: Ask, v: Means)
    requires
        crate::scope::suits(w, f),
        (given_by(*w.env).boxes)(ask.call.name, ask.args) == Some(v),
    ensures
        reply(f.env, ask) == Reply::Gives(v),
{
    reveal(reply);
    assert((f.env.boxes)(ask) == Reply::Gives(v));
}

/// The events behind rows and those behind more.
proof fn lemma_both_behind(a: Table, b: Table)
    ensures
        behind(a + b) == behind(a).union(behind(b)),
    decreases b.len(),
{
    if b.len() == 0 {
        assert(a + b =~= a);
        assert(behind(a).union(behind(b)) =~= behind(a));
    } else {
        assert((a + b).drop_last() =~= a + b.drop_last());
        lemma_both_behind(a, b.drop_last());
        assert(behind(a + b) =~= behind(a).union(behind(b)));
    }
}

} // verus!

/// What an answer for a row sets.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    ensures
        record_of(r) == added(value_of(*v), names_if(*names)),
)]
fn answer_row(v: &Value, names: &Option<Vec<String>>) -> Row {
    let none: Row = Vec::new();
    let columns = match one(v) {
        Value::Map(row) => row,
        _ => &none,
    };
    proof! { assert(record_of(*columns) =~= columns_of(value_of(*v))); }
    let Some(names) = names else {
        return map_again(columns);
    };
    let mut out: Row = Vec::new();
    let mut i: usize = 0;
    proof_decl! { let ghost all = added(value_of(*v), Some(names_of(*names))); }
    proof! { assert(record_of(out) =~= all.take(0)); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= names@.len(),
            all.len() == names@.len(),
            all == added(value_of(*v), Some(names_of(*names))),
            record_of(*columns) == columns_of(value_of(*v)),
            record_of(out) == all.take(i as int),
        decreases names@.len() - i,
    ))]
    while i < names.len() {
        proof_decl! { let ghost was = record_of(out); }
        out.push((names[i].clone(), own_value(columns, names[i].as_str())));
        proof! {
            assert(record_of(out) =~= was.push(all[i as int]));
            assert(all.take(i + 1) =~= all.take(i as int).push(all[i as int]));
        }
        i += 1;
    }
    proof! { assert(all.take(i as int) =~= all); }
    out
}

/// Whether a row of one of the inputs has a column.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    ensures
        match r {
            Ok(r) => r == some_row_has(tables_of(inputs@), name@),
            Err(why) => why == Ended::Lacks(Lacks::Budget),
        },
)]
fn had(inputs: &Vec<Vec<Line>>, name: &str, budget: &Budget) -> Result<bool, Ended> {
    let wanted = characters(name);
    let mut i: usize = 0;
    proof_decl! { let ghost all = tables_of(inputs@); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= inputs@.len(),
            wanted@ == name@,
            all == tables_of(inputs@),
            all.len() == inputs@.len(),
            forall|a: int, b: int|
                0 <= a < i && 0 <= b < all[a].len() ==> (#[trigger] value_at(all[a][b].row, name@))
                    is Missing,
        decreases inputs@.len() - i,
    ))]
    while i < inputs.len() {
        budget.compare(inputs[i].len())?;
        let mut k: usize = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i < inputs@.len(),
                k <= inputs@[i as int]@.len(),
                wanted@ == name@,
                all == tables_of(inputs@),
                all.len() == inputs@.len(),
                all[i as int].len() == inputs@[i as int]@.len(),
                forall|a: int, b: int|
                    0 <= a < i && 0 <= b < all[a].len() ==> (#[trigger] value_at(
                        all[a][b].row,
                        name@,
                    )) is Missing,
                forall|b: int|
                    0 <= b < k ==> (#[trigger] value_at(all[i as int][b].row, name@)) is Missing,
            decreases inputs@[i as int]@.len() - k,
        ))]
        while k < inputs[i].len() {
            let row = &inputs[i][k].row;
            proof! { assert(all[i as int][k as int] == line_of(inputs@[i as int]@[k as int])); }
            if let Some(at) = find(row, &wanted) {
                proof! { assert(record_of(**row)[at as int].1 == value_of(row@[at as int].1)); }
                if !matches!(row[at].1, Value::Missing) {
                    proof! {
                        assert(!(value_at(all[i as int][k as int].row, name@) is Missing));
                    }
                    return Ok(true);
                }
            }
            k += 1;
        }
        i += 1;
    }
    Ok(false)
}

/// The columns of a row of an answer to all inputs.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    ensures
        match r {
            Ok(r) => record_of(r) == kept_of_answer(
                value_of(*v),
                names_if(*names),
                tables_of(inputs@),
            ),
            Err(why) => why == Ended::Lacks(Lacks::Budget),
        },
)]
fn kept_row(
    v: &Value,
    names: &Option<Vec<String>>,
    inputs: &Vec<Vec<Line>>,
    budget: &Budget,
) -> Result<Row, Ended> {
    let Value::Map(row) = one(v) else {
        let r: Row = Vec::new();
        proof! {
            reveal(Seq::filter);
            assert(record_of(r) =~= Seq::empty());
            assert(columns_of(value_of(*v)) =~= Seq::empty());
        }
        return Ok(r);
    };
    proof! { assert(columns_of(value_of(*v)) == record_of(*row)); }
    let Some(names) = names else {
        return Ok(map_again(row));
    };
    let mut out: Row = Vec::new();
    let mut i: usize = 0;
    proof_decl! {
        let ghost all = record_of(*row);
        let ghost stays = |c: (Text, Means)|
            names_of(*names).contains(c.0) || some_row_has(tables_of(inputs@), c.0);
    }
    proof! {
        reveal(Seq::filter);
        assert(record_of(out) =~= all.take(0).filter(stays));
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= row@.len(),
            all == record_of(*row),
            all.len() == row@.len(),
            stays == (|c: (Text, Means)|
                names_of(*names).contains(c.0) || some_row_has(tables_of(inputs@), c.0)),
            record_of(out) == all.take(i as int).filter(stays),
        decreases row@.len() - i,
    ))]
    while i < row.len() {
        proof! {
            reveal(Seq::filter);
            assert(all.take(i + 1).drop_last() =~= all.take(i as int));
            assert(all.take(i + 1).last() == all[i as int]);
            assert(all[i as int] == (row@[i as int].0@, value_of(row@[i as int].1)));
        }
        if listed(names, row[i].0.as_str()) || had(inputs, row[i].0.as_str(), budget)? {
            proof_decl! { let ghost was = record_of(out); }
            out.push((row[i].0.clone(), again(&row[i].1)));
            proof! { assert(record_of(out) =~= was.push(all[i as int])); }
        }
        i += 1;
    }
    proof! {
        assert(all.take(i as int) =~= all);
        lemma_filtered_same(
            all,
            stays,
            |c: (Text, Means)|
                names_of(*names).contains(c.0) || some_row_has(
                    tables_of(inputs@),
                    c.0,
                ),
        );
    }
    Ok(out)
}

/// A row with the columns of another; where both have one, the other's.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    ensures
        line_of(r) == (Tuple { row: over(line_of(*of).row, record_of(*more)), ..line_of(*of) }),
)]
fn with_more(of: &Line, more: &Row) -> Line {
    let mut row = map_again(&of.row);
    let mut i: usize = 0;
    proof_decl! {
        let ghost was = line_of(*of).row;
        let ghost new = record_of(*more);
    }
    proof! { assert(over(was, new.take(0)) == was); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= more@.len(),
            was == record_of(*of.row),
            new == record_of(*more),
            new.len() == more@.len(),
            record_of(row) == over(was, new.take(i as int)),
        decreases more@.len() - i,
    ))]
    while i < more.len() {
        proof! {
            let upto = new.take(i + 1);
            assert(upto.drop_last() =~= new.take(i as int));
            assert(upto.last() == new[i as int]);
            assert(new[i as int] == (more@[i as int].0@, value_of(more@[i as int].1)));
        }
        set(&mut row, more[i].0.clone(), again(&more[i].1));
        i += 1;
    }
    proof! { assert(new.take(i as int) =~= new); }
    Line::new(row, of.behind.again())
}

/// The events behind all rows of some tables.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    ensures
        match r {
            Ok(r) => r.ids() == behind(tables_of(of@).flatten()),
            Err(why) => why == Ended::Lacks(Lacks::Budget),
        },
)]
fn all_behind(of: &Vec<Vec<Line>>, budget: &Budget) -> Result<Behind, Ended> {
    let mut out = Union::none();
    let mut i: usize = 0;
    proof_decl! { let ghost all = tables_of(of@); }
    proof! {
        assert(all.take(0) =~= Seq::empty());
        assert(all.take(0).flatten() =~= Seq::empty());
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            all == tables_of(of@),
            all.len() == of@.len(),
            out.ids() == behind(all.take(i as int).flatten()),
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        let mut k: usize = 0;
        proof_decl! {
            let ghost before = all.take(i as int).flatten();
            let ghost rows = lines_of(of@[i as int]@);
        }
        proof! {
            assert(before + rows.take(0) =~= before);
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i < of@.len(),
                k <= of@[i as int]@.len(),
                rows == lines_of(of@[i as int]@),
                rows.len() == of@[i as int]@.len(),
                out.ids() == behind(before + rows.take(k as int)),
            decreases of@[i as int]@.len() - k,
        ))]
        while k < of[i].len() {
            proof! {
                let more = before + rows.take(k + 1);
                assert(more.drop_last() =~= before + rows.take(k as int));
                assert(more.last() == line_of(of@[i as int]@[k as int]));
            }
            out = out.and(&of[i][k].behind);
            k += 1;
        }
        proof! {
            assert(rows.take(k as int) =~= rows);
            assert(all.take(i + 1) =~= all.take(i as int).push(rows));
            crate::members::lemma_one_more(all.take(i as int), rows);
        }
        i += 1;
    }
    proof! { assert(all.take(i as int) =~= all); }
    out.all(budget)
}

/// The rows of an answer to all inputs together.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    ensures
        match r {
            Ok(r) => Ok::<Table, opentide_semantics::env::Stop>(lines_of(r@)) == said_of_all(
                Reply::Gives(value_of(*v)),
                names_if(*names),
                tables_of(inputs@),
            ),
            Err(why) => why == Ended::Lacks(Lacks::Budget),
        },
)]
fn answer_rows(
    v: &Value,
    names: &Option<Vec<String>>,
    inputs: &Vec<Vec<Line>>,
    budget: &Budget,
) -> Result<Vec<Line>, Ended> {
    let all = elements(v);
    let behind_all = all_behind(inputs, budget)?;
    let mut out: Vec<Line> = Vec::with_capacity(all.len());
    let mut i: usize = 0;
    proof_decl! {
        let ghost given = values_of(all);
        let ghost is_row = |r: Means| formal_one(r) is Map;
        let ghost as_row = |r: Means|
            Tuple {
                row: kept_of_answer(r, names_if(*names), tables_of(inputs@)),
                behind: behind(tables_of(inputs@).flatten()),
            };
    }
    proof! {
        reveal(said_of_all);
        reveal(Seq::filter);
        assert(lines_of(out@) =~= given.take(0).filter(is_row).map_values(as_row));
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= all@.len(),
            given == values_of(all),
            given.len() == all@.len(),
            is_row == (|r: Means| formal_one(r) is Map),
            as_row == (|r: Means|
                Tuple {
                    row: kept_of_answer(r, names_if(*names), tables_of(inputs@)),
                    behind: behind(tables_of(inputs@).flatten()),
                }),
            behind_all.ids() == behind(tables_of(inputs@).flatten()),
            lines_of(out@) == given.take(i as int).filter(is_row).map_values(as_row),
        decreases all@.len() - i,
    ))]
    while i < all.len() {
        proof_decl! {
            let ghost was = lines_of(out@);
            let ghost upto = given.take(i + 1);
        }
        proof! {
            reveal(Seq::filter);
            assert(upto.drop_last() =~= given.take(i as int));
            assert(upto.last() == value_of(all@[i as int]));
        }
        if matches!(one(&all[i]), Value::Map(_)) {
            let line = Line::new(
                kept_row(&all[i], names, inputs, budget)?,
                behind_all.again(),
            );
            proof! { assert(line_of(line) == as_row(value_of(all@[i as int]))); }
            out.push(line);
            proof! {
                assert(lines_of(out@) =~= was.push(as_row(upto.last())));
                assert(upto.filter(is_row).map_values(as_row) =~= was.push(as_row(upto.last())));
            }
        }
        i += 1;
    }
    proof! {
        assert(given.take(i as int) =~= given);
        assert(present_rows(value_of(*v)) == given.filter(is_row));
    }
    Ok(out)
}

/// What an answer makes of a row.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    ensures
        Ok::<Table, opentide_semantics::env::Stop>(lines_of(r@)) == said_of_one(
            Reply::Gives(value_of(*v)),
            may_drop,
            names_if(*names),
            line_of(*line),
        ),
)]
fn answer_to(v: &Value, may_drop: bool, names: &Option<Vec<String>>, line: &Line) -> Vec<Line> {
    let mut out: Vec<Line> = Vec::new();
    proof! { reveal(said_of_one); }
    if may_drop && matches!(v, Value::Missing) {
        proof! { assert(lines_of(out@) =~= Seq::empty()); }
        return out;
    }
    let more = answer_row(v, names);
    out.push(with_more(line, &more));
    proof! { assert(lines_of(out@) =~= seq![line_of(out@[0])]); }
    out
}

/// What a box makes of the row with this number.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    requires
        asks_box(*w.env, call.name@),
        all_held(*w, call_parts(opaque_of(*call))),
        inputs@.len() > 0,
        i < inputs@[0]@.len(),
    ensures
        gives(
            *w,
            at,
            of_each(opaque_of(*call), tables_of(inputs@), may_drop, names_if(*names)),
            i as int,
            to_table(r),
        ),
    decreases w.left, *call, 0nat,
)]
fn answer_nth(
    w: &Here<'_>,
    call: &Opaque,
    inputs: &Vec<Vec<Line>>,
    may_drop: bool,
    names: &Option<Vec<String>>,
    i: usize,
    at: Scope<'_>,
) -> Result<Vec<Line>, Ended> {
    let line = &inputs[0][i];
    let on = Scope {
        row: &line.row,
        ..at
    };
    proof! {
        lemma_both(
            module_of(*w.module),
            each_argument(arguments_of(call.args)).flatten(),
            match opaque_of(*call).holds {
                Some(p) => one_predicate(*p),
                None => Seq::empty(),
            },
        );
    }
    let args = arguments(w, &call.args, on);
    proof_decl! { let ghost given = to_values(args); }
    let said = match args {
        Ok(args) => w.env.says(&call.name, &args),
        Err(why) => Err(why),
    };
    proof_decl! { let ghost known = said; }
    let r = match said {
        Ok(v) => Ok(answer_to(&v, may_drop, names, line)),
        Err(why) => Err(why),
    };
    proof! {
        assert forall|f: World, s: Sees| is_here(*w, at, f, s) implies agrees(
            *w,
            to_table(r),
            #[trigger] of_each(opaque_of(*call), tables_of(inputs@), may_drop, names_if(*names))(
                f,
                s,
            )(i as int),
        ) by {
            let here = s.part(9).on(i as nat, line_of(*line).row);
            assert(tables_of(inputs@)[0][i as int] == line_of(*line));
            assert(is_here(*w, on, f, here));
            lemma_arguments(f, arguments_of(call.args), here);
            assert(agrees(
                *w,
                given,
                each(call.args@.len(), of_arguments(arguments_of(call.args))(f, here)),
            ));
            if let (Ok(args), Ok(v)) = (given, known) {
                lemma_reply(
                    *w,
                    f,
                    Ask {
                        call: opaque_of(*call),
                        args,
                        inputs: tables_of(inputs@),
                        site: here.site,
                    },
                    value_of(v),
                );
            }
        }
    }
    r
}

/// The answer to all inputs together.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    requires
        asks_box(*w.env, call.name@),
        all_held(*w, call_parts(opaque_of(*call))),
    ensures
        forall|f: World, s: Sees| #[trigger] is_here(*w, at, f, s) ==> agrees(
            *w,
            to_table(r),
            match formal_arguments(f, arguments_of(call.args), s.part(9)) {
                Err(stop) => Err(stop),
                Ok(args) => said_of_all(
                    reply(
                        f.env,
                        Ask {
                            call: opaque_of(*call),
                            args,
                            inputs: tables_of(inputs@),
                            site: s.part(9).site,
                        },
                    ),
                    names_if(*names),
                    tables_of(inputs@),
                ),
            },
        ),
    decreases w.left, *call, 0nat,
)]
fn answer_all(
    w: &Here<'_>,
    call: &Opaque,
    inputs: &Vec<Vec<Line>>,
    names: &Option<Vec<String>>,
    at: Scope<'_>,
) -> Result<Vec<Line>, Ended> {
    proof! {
        lemma_both(
            module_of(*w.module),
            each_argument(arguments_of(call.args)).flatten(),
            match opaque_of(*call).holds {
                Some(p) => one_predicate(*p),
                None => Seq::empty(),
            },
        );
    }
    let args = arguments(w, &call.args, at);
    proof_decl! { let ghost given = to_values(args); }
    let said = match args {
        Ok(args) => w.env.says(&call.name, &args),
        Err(why) => Err(why),
    };
    proof_decl! { let ghost known = said; }
    let r = match said {
        Ok(v) => answer_rows(&v, names, inputs, w.budget),
        Err(why) => Err(why),
    };
    proof! {
        assert forall|f: World, s: Sees| #[trigger] is_here(*w, at, f, s) implies agrees(
            *w,
            to_table(r),
            match formal_arguments(f, arguments_of(call.args), s.part(9)) {
                Err(stop) => Err(stop),
                Ok(args) => said_of_all(
                    reply(
                        f.env,
                        Ask {
                            call: opaque_of(*call),
                            args,
                            inputs: tables_of(inputs@),
                            site: s.part(9).site,
                        },
                    ),
                    names_if(*names),
                    tables_of(inputs@),
                ),
            },
        ) by {
            let own = s.part(9);
            assert(is_here(*w, at, f, own));
            lemma_arguments(f, arguments_of(call.args), own);
            assert(agrees(
                *w,
                given,
                each(call.args@.len(), of_arguments(arguments_of(call.args))(f, own)),
            ));
            if let (Ok(args), Ok(v)) = (given, known) {
                lemma_reply(
                    *w,
                    f,
                    Ask {
                        call: opaque_of(*call),
                        args,
                        inputs: tables_of(inputs@),
                        site: own.site,
                    },
                    value_of(v),
                );
            }
        }
    }
    r
}

/// The table of a box, given its inputs'.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    requires
        asks_box(*w.env, call.name@),
        all_held(*w, call_parts(opaque_of(*call))),
    ensures
        forall|f: World, s: Sees| is_here(*w, at, f, s) ==> agrees(
            *w,
            to_table(r),
            #[trigger] answered(
                f,
                opaque_of(*call),
                tables_of(inputs@),
                rows,
                names_if(*names),
                s.part(9),
            ),
        ),
    decreases w.left, *call, 1nat,
)]
fn answers(
    w: &Here<'_>,
    call: &Opaque,
    inputs: &Vec<Vec<Line>>,
    rows: BoxRows,
    names: &Option<Vec<String>>,
    at: Scope<'_>,
) -> Result<Vec<Line>, Ended> {
    if matches!(rows, BoxRows::Any) || inputs.is_empty() {
        let r = answer_all(w, call, inputs, names, at);
        proof! { reveal(answered); }
        return r;
    }
    let may_drop = matches!(rows, BoxRows::Some);
    let many = inputs[0].len();
    let mut out: Vec<Line> = Vec::with_capacity(many);
    let mut i: usize = 0;
    proof_decl! {
        let ghost each_one = of_each(
            opaque_of(*call),
            tables_of(inputs@),
            may_drop,
            names_if(*names),
        );
    }
    proof! {
        lemma_no_rows(*w, at, each_one);
        assert(lines_of(out@) =~= Seq::empty());
        assert forall|f: World, s: Sees| is_here(*w, at, f, s) implies #[trigger] answered(
            f,
            opaque_of(*call),
            tables_of(inputs@),
            rows,
            names_if(*names),
            s.part(9),
        ) == opentide_semantics::env::each_row(many as nat, each_one(f, s)) by {
            lemma_each_row(f, opaque_of(*call), tables_of(inputs@), rows, names_if(*names), s);
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            all_held(*w, call_parts(opaque_of(*call))),
            asks_box(*w.env, call.name@),
            i <= many,
            inputs@.len() > 0,
            many == inputs@[0]@.len(),
            each_one == of_each(
                opaque_of(*call),
                tables_of(inputs@),
                may_drop,
                names_if(*names),
            ),
            rows_give(*w, at, each_one, i as nat, Ok(lines_of(out@))),
            forall|f: World, s: Sees| is_here(*w, at, f, s) ==> #[trigger] answered(
                f,
                opaque_of(*call),
                tables_of(inputs@),
                rows,
                names_if(*names),
                s.part(9),
            ) == opentide_semantics::env::each_row(many as nat, each_one(f, s)),
        decreases many - i,
    ))]
    while i < many {
        let made = answer_nth(w, call, inputs, may_drop, names, i, at);
        proof_with! { Ghost(*w), Ghost(at), Ghost(each_one), Ghost(i as nat), Ghost(many as nat) }
        rows::add_rows(&mut out, made)?;
        i += 1;
    }
    Ok(out)
}

verus! {

/// Where its inputs end, so does a box.
#[verifier::spinoff_prover]
proof fn lemma_no_box(
    w: Here,
    at: Scope,
    p: means::Plan,
    given: Result<Seq<Table>, Ended>,
    why: Ended,
)
    requires
        given is Err,
        p matches means::Plan::Opaque { call, inputs, rows, .. } && all_give(
            w,
            at,
            crate::plans::of_plans(inputs),
            inputs.len(),
            given,
        ) && if given->Err_0 is Row && rows is Any {
            forall|f: World, s: Sees|
                is_here(w, at, f, s) ==> agrees(
                    w,
                    Err::<Table, Ended>(why),
                    #[trigger] after_dropped(formal_arguments(f, call.args, s.part(9))),
                )
        } else {
            given->Err_0 == why
        },
    ensures
        is_table(w, at, p, Err(why)),
{
    assert forall|f: World, s: Sees| is_here(w, at, f, s) implies agrees(
        w,
        to_table(Err(why)),
        #[trigger] formal_table(f, p, s),
    ) by {
        box_is(f, p, s);
        if let means::Plan::Opaque { call, inputs, rows, .. } = p {
            lemma_tables(f, inputs, s);
            assert(agrees(w, given, each(inputs.len(), crate::plans::of_plans(inputs)(f, s))));
            if given->Err_0 is Row && rows is Any {
                assert(agrees(
                    w,
                    Err::<Table, Ended>(why),
                    after_dropped(formal_arguments(f, call.args, s.part(9))),
                ));
            }
        }
    }
}

} // verus!

/// Why a box ends whose inputs drop the row and that is asked once.
#[verus_spec(r =>
    requires
        all_held(*w, call_parts(opaque_of(*call))),
    ensures
        forall|f: World, s: Sees| is_here(*w, at, f, s) ==> agrees(
            *w,
            Err::<Table, Ended>(r),
            #[trigger] after_dropped(formal_arguments(f, opaque_of(*call).args, s.part(9))),
        ),
    decreases w.left, *call,
)]
fn box_dropped(w: &Here<'_>, call: &Opaque, at: Scope<'_>) -> Ended {
    proof! {
        lemma_both(
            module_of(*w.module),
            each_argument(arguments_of(call.args)).flatten(),
            match opaque_of(*call).holds { Some(p) => one_predicate(*p), None => Seq::empty() },
        );
    }
    let args = crate::terms::arguments(w, &call.args, at);
    proof_decl! { let ghost given = to_values(args); }
    proof! {
        assert forall|f: World, s: Sees| #[trigger] is_here(*w, at, f, s) implies agrees(
            *w,
            given,
            formal_arguments(f, opaque_of(*call).args, s.part(9)),
        ) by {
            assert(is_here(*w, at, f, s.part(9)));
            lemma_arguments(f, opaque_of(*call).args, s.part(9));
            assert(agrees(
                *w,
                given,
                each(call.args@.len(), of_arguments(arguments_of(call.args))(f, s.part(9))),
            ));
        }
    }
    match args {
        Ok(_) => Ended::Row,
        Err(why) => why,
    }
}

/// "A part whose answer nobody can compute from the query": what the
/// environment says it answers.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    requires
        all_held(*w, plan(plan_of(*p))),
        p is Opaque,
    ensures
        is_table(*w, at, plan_of(*p), r),
    decreases w.left, *p, 0nat,
)]
pub(crate) fn boxed(w: &Here<'_>, p: &Plan, at: Scope<'_>) -> Result<Vec<Line>, Ended> {
    let Plan::Opaque {
        call,
        inputs,
        rows,
        sets,
    } = p
    else {
        return Err(Ended::Lacks(Lacks::Module));
    };
    proof! { lemma_plan(module_of(*w.module), *p); }
    proof! { lemma_box_asked(*w, Part::Plan(plan_of(*p)), Seq::empty()); }
    let found = match tables(w, inputs, at) {
        Ok(found) => found,
        Err(first) => {
            proof_decl! { let ghost given = Err::<Seq<Table>, Ended>(first); }
            // What a box over a table is asked once stands beside its inputs.
            let why = if matches!(first, Ended::Row) && matches!(rows, BoxRows::Any) {
                box_dropped(w, call, at)
            } else {
                first
            };
            proof! { lemma_no_box(*w, at, plan_of(*p), given, why); }
            return Err(why);
        }
    };
    let r = answers(w, call, &found, *rows, sets, at);
    proof! {
        assert forall|f: World, s: Sees| is_here(*w, at, f, s) implies agrees(
            *w,
            to_table(r),
            #[trigger] formal_table(f, plan_of(*p), s),
        ) by {
            box_is(f, plan_of(*p), s);
            lemma_tables(f, plans_of(*inputs), s);
            assert(agrees(
                *w,
                Ok(tables_of(found@)),
                each(inputs@.len(), crate::plans::of_plans(plans_of(*inputs))(f, s)),
            ));
        }
    }
    r
}
