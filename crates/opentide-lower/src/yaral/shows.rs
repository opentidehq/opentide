//! What a row shows behind `select` and `unselect`: the columns that the meaning of the query
//! says (`meaning::stages::after::shown`), but for those of the module's own, whose names start
//! with `$`: `select` drops the event's `$id` and `$time`, which the page keeps.
//!
//! Only ghost code: a normal build has none of it.

use opentide_semantics::env::{Scope, Stop, Table};
use opentide_semantics::json as formal;
use opentide_semantics::kept_columns::{lemma_left, lemma_listed, lemma_over, lemma_with};
use opentide_semantics::meaning::{World, table};
use opentide_semantics::module as means;
use opentide_semantics::nodes::{names_it, staying};
use opentide_semantics::value::{Record, Text, Value, holds, over, own, place, value_at};
use opentide_yaral::reading::{Kind, Listed, Part, Path, Query, Step as Raw};
use vstd::prelude::*;

use super::boxes::lemma_grows_on;
use super::expr::gives_value;
use super::fits::{grows, proved_in};
use super::meaning::asked::Step;
use super::meaning::fields::{named, rootless, step_of, steps_of};
use super::meaning::stages::after::{
    Found, column_name, event_fields, field_name, is_mandatory, is_of_events, listed_of,
    listed_value, lists, name_of, selected, shown,
};
use super::meaning::stages::events::Ctx as Meant;
use super::meaning::stages::reads::{is_table, match_by, variables};
use super::page::{
    is_a_row, lemma_one_more, lemma_terms_give, lemma_worth_from, list_covered, listed, listed_on,
    listed_ready, rows_fit, terms_worth,
};
use super::spelled::unique::{lemma_walked_text, spelled};
use super::spelled::{below_root, named_root, written_of_path};
use super::steps::{
    is_over, just, keys_read, lemma_map_read, names_of, nothing, sets_read, texts_of,
};
use super::tail::After;
use super::{Ctx, Lowering, Matched};
use crate::form::{Term, Value as _};
use crate::made::says_plan;
use crate::told::gives;
use crate::told::rows::{lemma_map_on, set_on, within};

verus! {

/// Whether two rows have the same columns with the same values, but for the module's own.
pub(super) open spec fn same_columns(a: Record, b: Record) -> bool {
    forall|c: Text| !own(c) ==> #[trigger] same_at(a, b, c)
}

/// Whether two rows have the same of one column.
pub(super) open spec fn same_at(a: Record, b: Record, c: Text) -> bool {
    holds(a, c) == holds(b, c) && value_at(a, c) == value_at(b, c)
}

/// The terms of some columns.
pub(super) open spec fn terms_of(set: Seq<(String, Term)>) -> Seq<Term> {
    set.map_values(|one: (String, Term)| one.1)
}

/// The parts that `select` lists.
pub(super) open spec fn select_of(meant: Meant) -> Seq<Part> {
    listed_of(meant.query.select@)
}

/// The parts among which the name of a listed one is told: those of `select` in a search of
/// events, and those of `match` where it groups.
pub(super) open spec fn among(meant: Meant) -> Seq<Part> {
    if is_of_events(meant) {
        select_of(meant)
    } else {
        match_by(meant.query)
    }
}

/// Whether a row has something for each part that `select` lists: in a search of events a
/// field, or a variable that has its value; of a group, one of its columns.
pub(super) open spec fn has_listed(meant: Meant, f: Found) -> bool {
    forall|k: int|
        #![trigger select_of(meant)[k]]
        0 <= k < select_of(meant).len() ==> {
            let part = select_of(meant)[k];
            let name = name_of(among(meant), part);
            if is_of_events(meant) {
                part.is is Field || (f.asked.held.contains_key(name) && f.asked.held[name]
                    == listed_value(f, part))
            } else {
                holds(f.columns, name) && value_at(f.columns, name) == listed_value(f, part)
            }
        }
}

/// The value under a name that a row has once.
proof fn lemma_once(r: Record, k: int)
    requires
        0 <= k < r.len(),
        forall|i: int| 0 <= i < r.len() && i != k ==> (#[trigger] r[i]).0 != r[k].0,
    ensures
        holds(r, r[k].0),
        value_at(r, r[k].0) == r[k].1,
    decreases r.len(),
{
    let name = r[k].0;
    if k < r.len() - 1 {
        let rest = r.drop_last();
        assert(rest[k] == r[k]);
        assert forall|i: int| 0 <= i < rest.len() && i != k implies (#[trigger] rest[i]).0
            != rest[k].0 by {
            assert(rest[i] == r[i]);
        }
        assert(r[r.len() - 1].0 != name);
        lemma_once(rest, k);
        assert(place(r, name) == place(rest, name));
        lemma_place_in(rest, name);
        assert(rest[place(rest, name)] == r[place(rest, name)]);
    } else {
        assert(r.last() == r[k]);
    }
}

/// What stays of a row, column by column.
proof fn lemma_stays(row: Record, keep: Option<means::Naming>, drop: means::Naming, c: Text)
    ensures
        holds(staying(row, keep, drop), c) == (holds(row, c) && !names_it(drop, c) && (
        keep matches Some(of) ==> names_it(of, c))),
        holds(staying(row, keep, drop), c) ==> value_at(staying(row, keep, drop), c) == value_at(
            row,
            c,
        ),
{
    let stays = |c: (Text, Value)|
        !names_it(drop, c.0) && match keep {
            Some(of) => names_it(of, c.0),
            None => true,
        };
    assert(staying(row, keep, drop) == row.filter(stays));
    lemma_left(row, stays, c);
}

/// The place of a name is in the row.
proof fn lemma_place_in(r: Record, name: Text)
    ensures
        -1 <= place(r, name) < r.len(),
    decreases r.len(),
{
    if r.len() > 0 {
        lemma_place_in(r.drop_last(), name);
    }
}

/// What a row of events shows of one column once the first `n` listed things are set.
proof fn lemma_selected_at(meant: Meant, f: Found, row: Record, n: int, c: Text)
    requires
        is_of_events(meant),
        0 <= n <= select_of(meant).len(),
        has_listed(meant, f),
        forall|i: int, k: int|
            0 <= i < k < select_of(meant).len() ==> name_of(
                select_of(meant),
                #[trigger] select_of(meant)[i],
            ) != name_of(select_of(meant), #[trigger] select_of(meant)[k]),
    ensures
        (forall|k: int|
            0 <= k < n ==> name_of(select_of(meant), #[trigger] select_of(meant)[k]) != c)
            ==> same_at(selected(meant, f, row, select_of(meant).take(n)), row, c),
        forall|k: int|
            0 <= k < n && name_of(select_of(meant), #[trigger] select_of(meant)[k]) == c ==> holds(
                selected(meant, f, row, select_of(meant).take(n)),
                c,
            ) && value_at(selected(meant, f, row, select_of(meant).take(n)), c) == listed_value(
                f,
                select_of(meant)[k],
            ),
    decreases n,
{
    let all = select_of(meant);
    let parts = all.take(n);
    if n > 0 {
        lemma_selected_at(meant, f, row, n - 1, c);
        assert(parts.drop_last() =~= all.take(n - 1));
        let part = all[n - 1];
        assert(parts.last() == part);
        let before = selected(meant, f, row, all.take(n - 1));
        let name = name_of(all, part);
        assert(selected(meant, f, row, parts) == opentide_semantics::value::with(
            before,
            name,
            listed_value(f, part),
        ));
        lemma_with(before, name, listed_value(f, part), c);
    } else {
        assert(parts =~= Seq::<Part>::empty());
    }
}

/// Names that a `map` keeps, with their values set, are all that a row has.
proof fn lemma_kept_and_set(row: Record, xs: Seq<(Text, means::Term)>, values: Seq<Value>, c: Text)
    requires
        values.len() == xs.len(),
        forall|i: int, k: int|
            0 <= i < k < xs.len() ==> (#[trigger] xs[i]).0 != (#[trigger] xs[k]).0,
    ensures
        ({
            let out = set_on(
                row,
                xs,
                Some(just(xs.map_values(|x: (Text, means::Term)| x.0))),
                nothing(),
                values,
            );
            &&& (forall|k: int| 0 <= k < xs.len() ==> (#[trigger] xs[k]).0 != c) ==> !holds(out, c)
            &&& forall|k: int|
                0 <= k < xs.len() && (#[trigger] xs[k]).0 == c ==> holds(out, c) && value_at(out, c)
                    == values[k]
        }),
{
    let names = xs.map_values(|x: (Text, means::Term)| x.0);
    let keep = just(names);
    let more = Seq::new(xs.len(), |k: int| (xs[k].0, values[k]));
    let left = staying(row, Some(keep), nothing());
    lemma_stays(row, Some(keep), nothing(), c);
    lemma_over(left, more, c);
    lemma_listed(more, c);
    if exists|k: int| 0 <= k < xs.len() && (#[trigger] xs[k]).0 == c {
        let k = choose|k: int| 0 <= k < xs.len() && (#[trigger] xs[k]).0 == c;
        assert(more[k].0 == c);
        assert forall|i: int| 0 <= i < more.len() && i != k implies (#[trigger] more[i]).0
            != more[k].0 by {
            assert(xs[i].0 != xs[k].0);
        }
        lemma_once(more, k);
        assert forall|i: int| 0 <= i < xs.len() && (#[trigger] xs[i]).0 == c implies i == k by {}
    } else {
        assert(!names.contains(c)) by {
            if names.contains(c) {
                let i = names.index_of(c);
                assert(xs[i].0 == c);
            }
        }
        if holds(more, c) {
            let i = choose|i: int| 0 <= i < more.len() && (#[trigger] more[i]).0 == c;
            assert(xs[i].0 == c);
        }
    }
}

/// A row with the listed columns alone shows what the meaning says.
proof fn lemma_row_selected(meant: Meant, f: Found, out: Record, names: Seq<Text>)
    requires
        select_of(meant).len() > 0,
        has_listed(meant, f),
        names.len() == select_of(meant).len(),
        forall|k: int|
            0 <= k < names.len() ==> #[trigger] names[k] == name_of(
                among(meant),
                select_of(meant)[k],
            ),
        forall|i: int, k: int|
            0 <= i < k < names.len() ==> #[trigger] names[i] != #[trigger] names[k],
        forall|c: Text|
            #![trigger holds(out, c)]
            {
                &&& (forall|k: int| 0 <= k < names.len() ==> #[trigger] names[k] != c) ==> !holds(
                    out,
                    c,
                )
                &&& forall|k: int|
                    0 <= k < names.len() && #[trigger] names[k] == c ==> holds(out, c) && value_at(
                        out,
                        c,
                    ) == listed_value(f, select_of(meant)[k])
            },
    ensures
        same_columns(out, shown(meant, f).row),
{
    let all = select_of(meant);
    let row = shown(meant, f).row;
    assert forall|c: Text| !own(c) implies #[trigger] same_at(out, row, c) by {
        assert(holds(out, c) == holds(out, c));
        if is_of_events(meant) {
            let vars = variables(meant.query).filter(|v: Text| !is_table(v));
            let must = |x: (Text, Value)| is_mandatory(x.0);
            let fields = event_fields(meant, f, vars, vars.len() > 1);
            let base = fields.filter(must);
            assert(row == selected(meant, f, base, all));
            assert(all.take(all.len() as int) =~= all);
            assert forall|i: int, k: int| 0 <= i < k < all.len() implies name_of(
                all,
                #[trigger] all[i],
            ) != name_of(all, #[trigger] all[k]) by {
                assert(names[i] != names[k]);
            }
            lemma_selected_at(meant, f, base, all.len() as int, c);
            lemma_left(fields, must, c);
            assert(!is_mandatory(c)) by {
                reveal_strlit("$id");
                reveal_strlit("$time");
            }
            if exists|k: int| 0 <= k < names.len() && #[trigger] names[k] == c {
                let k = choose|k: int| 0 <= k < names.len() && #[trigger] names[k] == c;
                assert(name_of(all, all[k]) == c);
            } else {
                assert forall|k: int| 0 <= k < all.len() implies name_of(all, #[trigger] all[k])
                    != c by {
                    assert(names[k] != c);
                }
            }
        } else {
            let by = match_by(meant.query);
            let listed = |x: (Text, Value)| lists(all, by, x.0);
            assert(row == f.columns.filter(listed));
            lemma_left(f.columns, listed, c);
            if exists|k: int| 0 <= k < names.len() && #[trigger] names[k] == c {
                let k = choose|k: int| 0 <= k < names.len() && #[trigger] names[k] == c;
                assert(name_of(by, all[k]) == c);
            } else if lists(all, by, c) {
                let k = choose|k: int| 0 <= k < all.len() && name_of(by, #[trigger] all[k]) == c;
                assert(names[k] == c);
            }
        }
    }
}

/// The `map` of a `select` gives each row with what the meaning shows of it: the columns that
/// are listed, each once, with their values.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_selected_rows(
    meant: Meant,
    first: Lowering,
    l: Lowering,
    ctx: Ctx,
    set: Vec<(String, Term)>,
    from: formal::Json,
    j: formal::Json,
    w: World,
    p: means::Plan,
    at: Scope,
    found: Seq<Found>,
)
    requires
        is_over(j, After::Select(set), from),
        says_plan(j, p),
        select_of(meant).len() > 0,
        set@.len() == select_of(meant).len(),
        forall|k: int|
            0 <= k < set@.len() ==> (#[trigger] set@[k]).0@ == name_of(
                among(meant),
                select_of(meant)[k],
            ),
        forall|i: int, k: int|
            0 <= i < k < set@.len() ==> (#[trigger] set@[i]).0@ != (#[trigger] set@[k]).0@,
        terms_worth(first, l, ctx, terms_of(set@), select_of(meant), false),
        forall|i: int|
            0 <= i < found.len() ==> listed_ready(first, ctx, #[trigger] found[i], select_of(meant))
                && has_listed(meant, found[i]),
        table(w, *p->Map_input, at.part(0)) matches Ok(rows) ==> rows_fit(
            l,
            ctx,
            w,
            at,
            rows,
            found,
        ),
    ensures
        p matches means::Plan::Map { input, .. } && says_plan(from, *input) && match table(
            w,
            *input,
            at.part(0),
        ) {
            Err(stop) => table(w, p, at) == Err::<Table, Stop>(stop),
            Ok(rows) => table(w, p, at) matches Ok(out) && out.len() == rows.len() && forall|i: int|

                0 <= i < rows.len() ==> (#[trigger] out[i]).behind == rows[i].behind
                    && same_columns(out[i].row, shown(meant, found[i]).row),
        },
{
    let parts = select_of(meant);
    let names = names_of(set@);
    lemma_map_read(j, from, set@, true, names, p);
    let xs = p->Map_set;
    let terms = xs.map_values(|x: (Text, means::Term)| x.1);
    opentide_semantics::equation::map_is(w, p, at);
    if let Ok(rows) = table(w, *p->Map_input, at.part(0)) {
        assert(keys_read(terms_of(set@), terms)) by {
            assert forall|k: int| 0 <= k < set@.len() implies crate::made::says_term(
                (#[trigger] terms_of(set@)[k]).formal(),
                terms[k],
            ) by {
                assert(xs[k].0 == set@[k].0@);
            }
        }
        lemma_terms_give(first, l, ctx, w, at, rows, found, terms_of(set@), parts, terms, false);
        let values = listed_on(rows, found, parts);
        let good = |row: Record| is_a_row(rows, row);
        assert forall|here: Scope, k: int|
            within(here, at) && good(here.row) && 0 <= k < xs.len() implies #[trigger] gives(
            w,
            xs[k].1,
            here,
            values(here.row)[k],
        ) by {
            assert(gives(w, terms[k], here, values(here.row)[k]));
        }
        assert forall|i: int| 0 <= i < rows.len() implies good(#[trigger] rows[i].row) by {}
        lemma_map_on(w, p, at, values, good);
        let out = table(w, p, at)->Ok_0;
        assert(xs.map_values(|x: (Text, means::Term)| x.0) =~= names) by {
            assert forall|k: int| 0 <= k < xs.len() implies (#[trigger] xs[k]).0 == names[k] by {}
        }
        assert forall|i: int, k: int| 0 <= i < k < xs.len() implies (#[trigger] xs[i]).0 != (
        #[trigger] xs[k]).0 by {
            assert(set@[i].0@ != set@[k].0@);
        }
        assert forall|i: int| 0 <= i < rows.len() implies (#[trigger] out[i]).behind
            == rows[i].behind && same_columns(out[i].row, shown(meant, found[i]).row) by {
            let f = found[i];
            let vs = values(rows[i].row);
            assert(vs == listed(f, parts));
            let made = out[i].row;
            assert(made == set_on(rows[i].row, xs, Some(just(names)), nothing(), vs));
            assert forall|c: Text|
                #![trigger holds(made, c)]
                {
                    &&& (forall|k: int| 0 <= k < names.len() ==> #[trigger] names[k] != c)
                        ==> !holds(made, c)
                    &&& forall|k: int|
                        0 <= k < names.len() && #[trigger] names[k] == c ==> holds(made, c)
                            && value_at(made, c) == listed_value(f, parts[k])
                } by {
                lemma_kept_and_set(rows[i].row, xs, vs, c);
                assert forall|k: int|
                    0 <= k < names.len() && #[trigger] names[k] == c implies holds(made, c)
                    && value_at(made, c) == listed_value(f, parts[k]) by {
                    assert(xs[k].0 == c);
                }
                if forall|k: int| 0 <= k < names.len() ==> #[trigger] names[k] != c {
                    assert forall|k: int| 0 <= k < xs.len() implies (#[trigger] xs[k]).0 != c by {
                        assert(names[k] != c);
                    }
                }
            }
            assert forall|i: int, k: int| 0 <= i < k < names.len() implies #[trigger] names[i]
                != #[trigger] names[k] by {
                assert(set@[i].0@ != set@[k].0@);
            }
            assert forall|k: int| 0 <= k < names.len() implies #[trigger] names[k] == name_of(
                among(meant),
                parts[k],
            ) by {
                assert(set@[k].0@ == names[k]);
            }
            lemma_row_selected(meant, f, made, names);
        }
    }
}

/// The `map` of an `unselect` gives each row of a group with what the meaning shows of it: its
/// columns without those that are listed.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_unselected_rows(
    meant: Meant,
    names: Vec<String>,
    from: formal::Json,
    j: formal::Json,
    w: World,
    p: means::Plan,
    at: Scope,
    found: Seq<Found>,
)
    requires
        is_over(j, After::Unselect(names), from),
        says_plan(j, p),
        !is_of_events(meant),
        select_of(meant).len() == 0,
        forall|c: Text|
            !own(c) ==> (#[trigger] texts_of(names@).contains(c) <==> lists(
                listed_of(meant.query.unselect@),
                match_by(meant.query),
                c,
            )),
        table(w, *p->Map_input, at.part(0)) matches Ok(rows) ==> rows.len() == found.len()
            && forall|i: int|
            0 <= i < rows.len() ==> same_columns((#[trigger] rows[i]).row, found[i].columns),
    ensures
        p matches means::Plan::Map { input, .. } && says_plan(from, *input) && match table(
            w,
            *input,
            at.part(0),
        ) {
            Err(stop) => table(w, p, at) == Err::<Table, Stop>(stop),
            Ok(rows) => table(w, p, at) matches Ok(out) && out.len() == rows.len() && forall|i: int|

                0 <= i < rows.len() ==> (#[trigger] out[i]).behind == rows[i].behind
                    && same_columns(out[i].row, shown(meant, found[i]).row),
        },
{
    let gone = texts_of(names@);
    let none = Seq::<(String, Term)>::empty();
    lemma_map_read(j, from, none, false, gone, p);
    let xs = p->Map_set;
    assert(xs.len() == 0);
    let values = |row: Record| Seq::<Value>::empty();
    lemma_map_on(w, p, at, values, |row: Record| true);
    if let Ok(rows) = table(w, *p->Map_input, at.part(0)) {
        let out = table(w, p, at)->Ok_0;
        let (unselect, by) = (listed_of(meant.query.unselect@), match_by(meant.query));
        assert forall|i: int| 0 <= i < rows.len() implies (#[trigger] out[i]).behind
            == rows[i].behind && same_columns(out[i].row, shown(meant, found[i]).row) by {
            let (row, f, made) = (rows[i].row, found[i], out[i].row);
            let more = Seq::new(xs.len(), |k: int| (xs[k].0, values(row)[k]));
            assert(more =~= Seq::<(Text, Value)>::empty());
            assert(made == over(staying(row, None, just(gone)), more));
            let left = |x: (Text, Value)| !lists(unselect, by, x.0);
            assert(shown(meant, f).row == f.columns.filter(left));
            assert forall|c: Text| !own(c) implies #[trigger] same_at(
                made,
                shown(meant, f).row,
                c,
            ) by {
                assert(same_at(row, f.columns, c));
                lemma_stays(row, None, just(gone), c);
                lemma_left(f.columns, left, c);
                assert(gone.contains(c) <==> lists(unselect, by, c));
            }
        }
    }
}

// ---- The names
/// Whether some steps are names alone, and none is empty.
pub(super) open spec fn names_alone(steps: Seq<Step>) -> bool {
    forall|i: int|
        0 <= i < steps.len() ==> (#[trigger] steps[i] matches Step::Name(name) && name.len() > 0)
}

/// Names are written with a dot between them.
proof fn lemma_named_spelled(steps: Seq<Step>)
    requires
        names_alone(steps),
    ensures
        spelled(steps) == named(steps),
        steps.len() > 0 ==> spelled(steps).len() > 0,
    decreases steps.len(),
{
    let texts = steps.map_values(
        |step: Step|
            match step {
                Step::Name(name) => name,
                Step::Key(key) => key,
                Step::Place(_) => Seq::empty(),
            },
    );
    assert(named(steps) == opentide_semantics::text::joined(texts, seq!['.']));
    if steps.len() > 0 {
        let before = steps.drop_last();
        assert forall|i: int| 0 <= i < before.len() implies (
        #[trigger] before[i] matches Step::Name(name) && name.len() > 0) by {
            assert(before[i] == steps[i]);
        }
        lemma_named_spelled(before);
        assert(texts.drop_last() =~= before.map_values(
            |step: Step|
                match step {
                    Step::Name(name) => name,
                    Step::Key(key) => key,
                    Step::Place(_) => Seq::empty(),
                },
        ));
        assert(steps.last() == steps[steps.len() - 1]);
        if steps.len() == 1 {
            assert(before =~= Seq::<Step>::empty());
        }
    }
}

/// The column that the lowering gives a field is named as the meaning names it.
pub(super) proof fn lemma_name_written(path: Path)
    requires
        names_alone(rootless(steps_of(path))),
    ensures
        written_of_path(path) == field_name(path),
{
    let raw = below_root(path.steps@);
    let under = rootless(steps_of(path));
    lemma_walked_text(named_root(path.steps@), raw);
    assert(raw.map_values(|step: Raw| step_of(step)) =~= under);
    lemma_named_spelled(under);
}

/// Whether a name is the one that a column has which `select` lists: that of the groups for a
/// field that `match` groups by, else the field as it is written; the name of a variable.
pub(super) open spec fn names_column(l: Lowering, part: Part, name: Text) -> bool {
    match part.is {
        Kind::Field(path) => {
            let written = written_of_path(path);
            ||| exists|i: int|
                0 <= i < l.matched@.len() && (#[trigger] l.matched@[i]).of@ == path.of@
                    && l.matched@[i].path@ == written && l.matched@[i].column@ == name
            ||| name == written && forall|i: int|
                0 <= i < l.matched@.len() ==> (#[trigger] l.matched@[i]).of@ != path.of@
                    || l.matched@[i].path@ != written
        },
        Kind::Variable(x) => name == x@,
        _ => true,
    }
}

/// Whether nothing whole is listed: the rows are groups, or each part is a variable.
pub(super) open spec fn names_known(parts: Seq<Part>, ctx: Ctx) -> bool {
    ctx is Grouped || forall|k: int| 0 <= k < parts.len() ==> (#[trigger] parts[k]).is is Variable
}

/// Whether some columns are those of the listed parts, each under a name of its own and with
/// its value.
pub(super) open spec fn set_listed(
    first: Lowering,
    l: Lowering,
    ctx: Ctx,
    set: Seq<(String, Term)>,
    parts: Seq<Part>,
) -> bool {
    &&& set.len() == parts.len()
    &&& forall|k: int| 0 <= k < set.len() ==> names_column(first, parts[k], (#[trigger] set[k]).0@)
    &&& forall|i: int, k: int|
        0 <= i < k < set.len() ==> (#[trigger] set[i]).0@ != (#[trigger] set[k]).0@
    &&& terms_worth(first, l, ctx, terms_of(set), parts, false)
}

/// One listed part more.
pub(super) proof fn lemma_set_more(
    first: Lowering,
    was: Lowering,
    is: Lowering,
    ctx: Ctx,
    set: Seq<(String, Term)>,
    parts: Seq<Part>,
    name: String,
    term: Term,
    part: Part,
)
    requires
        grows(first, was),
        proved_in(was),
        gives_value(was, is, term, part, ctx, 0),
        names_column(was, part, name@),
    ensures
        grows(first, is),
        proved_in(is),
        set_listed(first, was, ctx, set, parts) && (forall|k: int|
            0 <= k < set.len() ==> (#[trigger] set[k]).0@ != name@) ==> set_listed(
            first,
            is,
            ctx,
            set.push((name, term)),
            parts.push(part),
        ),
{
    lemma_grows_on(first, was, is);
    if set_listed(first, was, ctx, set, parts) {
        lemma_one_more(first, was, is, ctx, terms_of(set), parts, term, term, part, false);
        assert(terms_of(set.push((name, term))) =~= terms_of(set).push(term));
        assert(first.matched == was.matched);
        assert(names_column(first, part, name@));
    }
}

/// Whether a part that `unselect` lists is a column of the groups: a variable, or a field that
/// `match` groups by.
pub(super) open spec fn has_column_of(l: Lowering, part: Part) -> bool {
    match part.is {
        Kind::Field(path) => exists|i: int|
            0 <= i < l.matched@.len() && (#[trigger] l.matched@[i]).of@ == path.of@
                && l.matched@[i].path@ == written_of_path(path),
        _ => true,
    }
}

/// Whether some names are those of the parts that `unselect` lists, where each has a column.
pub(super) open spec fn left_listed(l: Lowering, names: Seq<String>, parts: Seq<Part>) -> bool {
    (forall|k: int| 0 <= k < parts.len() ==> has_column_of(l, #[trigger] parts[k])) ==> {
        &&& names.len() == parts.len()
        &&& forall|k: int|
            0 <= k < names.len() ==> names_column(l, parts[k], (#[trigger] names[k])@)
    }
}

/// Whether a query has one section of `select` or one of `unselect`, whose parts are proved.
pub(super) open spec fn one_list(query: Query) -> bool {
    ||| query.select@.len() == 1 && query.unselect@.len() == 0 && list_covered(query.select@[0].of@)
    ||| query.select@.len() == 0 && query.unselect@.len() == 1
}

/// Whether a step shows the columns that the section lists, where none is listed twice, or
/// leaves them out.
pub(super) open spec fn shows_step(
    first: Lowering,
    l: Lowering,
    ctx: Ctx,
    query: Query,
    step: After,
) -> bool {
    if query.select@.len() > 0 {
        let of = query.select@[0].of@;
        step matches After::Select(set) && (set@.len() == of.len() ==> set_listed(
            first,
            l,
            ctx,
            set@,
            of,
        ))
    } else {
        step matches After::Unselect(names) && left_listed(first, names@, query.unselect@[0].of@)
    }
}

/// What is said of columns behind a change of the session alone holds of those before it.
pub(super) proof fn lemma_set_from(
    first: Lowering,
    was: Lowering,
    is: Lowering,
    ctx: Ctx,
    set: Seq<(String, Term)>,
    parts: Seq<Part>,
)
    requires
        was == (Lowering { session: was.session, ..first }),
        grows(first, was),
        set_listed(was, is, ctx, set, parts),
    ensures
        set_listed(first, is, ctx, set, parts),
{
    lemma_worth_from(first, was, is, ctx, terms_of(set), parts, false);
    assert forall|k: int| 0 <= k < set.len() implies names_column(
        first,
        parts[k],
        (#[trigger] set[k]).0@,
    ) by {
        assert(names_column(was, parts[k], set[k].0@));
    }
}

/// Whether the columns of the groups are those of the fields that `match` groups by, each under
/// the name that the meaning gives it. `match_names` sets them; that it does is not proved.
pub(super) open spec fn groups_named(l: Lowering, by: Seq<Part>) -> bool {
    forall|i: int|
        #![trigger l.matched@[i]]
        0 <= i < l.matched@.len() ==> exists|k: int|
            0 <= k < by.len() && #[trigger] is_field_of(by, by[k], l.matched@[i])
}

/// Whether a field that `match` lists is this one, of names alone.
pub(super) open spec fn is_field_of(by: Seq<Part>, part: Part, one: Matched) -> bool {
    part.is matches Kind::Field(path) && names_alone(rootless(steps_of(path))) && path.of@
        == one.of@ && written_of_path(path) == one.path@ && one.column@ == column_name(by, path)
}

/// The column that the lowering names is the meaning's: of a variable, and of a field of names
/// alone that `match` groups by.
pub(super) proof fn lemma_group_column(l: Lowering, by: Seq<Part>, part: Part, name: Text)
    requires
        groups_named(l, by),
        has_column_of(l, part),
        names_column(l, part, name),
        part.is is Variable || (part.is matches Kind::Field(path) && names_alone(
            rootless(steps_of(path)),
        )),
    ensures
        name == name_of(by, part),
{
    if let Kind::Field(path) = part.is {
        let i = choose|i: int|
            0 <= i < l.matched@.len() && (#[trigger] l.matched@[i]).of@ == path.of@
                && l.matched@[i].path@ == written_of_path(path) && l.matched@[i].column@ == name;
        let k = choose|k: int|
            0 <= k < by.len() && #[trigger] is_field_of(by, by[k], l.matched@[i]);
        lemma_name_written(path);
        if let Kind::Field(other) = by[k].is {
            lemma_name_written(other);
            assert(field_name(path) == field_name(other));
            assert(column_name(by, path) == column_name(by, other));
        }
    }
}

/// So the columns that `unselect` drops of groups are those the meaning leaves out: what
/// [`lemma_unselected_rows`] asks of the names.
pub(super) proof fn lemma_left_names(
    l: Lowering,
    by: Seq<Part>,
    names: Seq<String>,
    parts: Seq<Part>,
)
    requires
        groups_named(l, by),
        left_listed(l, names, parts),
        forall|k: int|
            0 <= k < parts.len() ==> has_column_of(l, #[trigger] parts[k]) && (
            parts[k].is is Variable || (parts[k].is matches Kind::Field(path) && names_alone(
                rootless(steps_of(path)),
            ))),
    ensures
        forall|c: Text| #[trigger] texts_of(names).contains(c) <==> lists(parts, by, c),
{
    assert forall|k: int| 0 <= k < parts.len() implies names[k]@ == name_of(
        by,
        #[trigger] parts[k],
    ) by {
        lemma_group_column(l, by, parts[k], names[k]@);
    }
    assert forall|c: Text| #[trigger] texts_of(names).contains(c) <==> lists(parts, by, c) by {
        if texts_of(names).contains(c) {
            let k = choose|k: int| 0 <= k < names.len() && texts_of(names)[k] == c;
            assert(name_of(by, parts[k]) == c);
        }
        if lists(parts, by, c) {
            let k = choose|k: int| 0 <= k < parts.len() && name_of(by, #[trigger] parts[k]) == c;
            assert(texts_of(names)[k] == c);
        }
    }
}

/// One section lists what it lists.
pub(super) proof fn lemma_one_section(sections: Seq<Listed>)
    requires
        sections.len() == 1,
    ensures
        listed_of(sections) == sections[0].of@,
{
    let all = sections.map_values(|s: Listed| s.of@);
    assert(all =~= seq![sections[0].of@]);
    all.lemma_flatten_one_element();
}

} // verus!
