//! When a row of the module is what a condition or a value is asked of
//! (`meaning`): the columns that the lowering reads have the values that the
//! meaning gives.
//!
//! The proof of a condition starts from [`fits`]; that of a stage has to show
//! that the rows it gives fit the columns it leaves. What [`fits`] says holds
//! of fewer columns when it holds of more ([`lemma_fits_fewer`]).
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Ask, Reply, Scope};
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::second;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value};
#[cfg(verus_keep_ghost)]
use opentide_yaral::reading::Path;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::fields::{Input, Raw, Source};
#[cfg(verus_keep_ghost)]
use super::meaning::asked::{Asked, From, Root};
#[cfg(verus_keep_ghost)]
use super::meaning::fields::{
    column_value, field_value, looked, prefix, record, seen, step_of, whole,
};
#[cfg(verus_keep_ghost)]
use super::meaning::{counted, held};
#[cfg(verus_keep_ghost)]
use super::spelled::{
    Said, below_root, ends_repeated, own_name, read_name, walked, without_graph, written_as,
};
#[cfg(verus_keep_ghost)]
use super::{Ctx, Lowering, Placeholder};
#[cfg(verus_keep_ghost)]
use crate::told::gives;

verus! {

/// The first input of a variable at or behind `from`.
pub(super) open spec fn input_from(inputs: Seq<Input>, variable: Text, from: int) -> Option<int>
    decreases inputs.len() - from,
{
    if from < 0 || from >= inputs.len() {
        None
    } else if inputs[from].var@ == variable {
        Some(from)
    } else {
        input_from(inputs, variable, from + 1)
    }
}

/// The input of a variable (`Lowering::input_named`).
pub(super) open spec fn input_of(l: Lowering, variable: Text) -> Option<int> {
    input_from(l.inputs@, variable, 0)
}

/// The input that a path of the query is read from, and its typed steps
/// (`Lowering::locate`).
pub(super) open spec fn located(l: Lowering, path: Path) -> Option<(int, Seq<Said>)> {
    if !path.known {
        None
    } else {
        match input_of(l, path.of@) {
            Some(i) => {
                let below = below_root(path.steps@);
                let raw = if path.of@.len() == 0 {
                    below
                } else {
                    without_graph(l.inputs@[i].source is Graph, below)
                };
                Some((i, walked(source_root(l.inputs@[i].source, path.steps@), raw).steps))
            },
            None => None,
        }
    }
}

/// The root that a path of a variable is read from: the one it names, else
/// that of the variable's source.
pub(super) open spec fn source_root(source: Source, raw: Seq<Raw>) -> Root {
    match prefix(raw.map_values(|step: Raw| step_of(step))) {
        Some(root) => root,
        None => if source is Graph {
            Root::Graph
        } else if source is Detections {
            Root::Detection
        } else {
            Root::Udm
        },
    }
}

/// The typed steps of a path that is located.
pub(super) open spec fn steps_at(l: Lowering, path: Path) -> Seq<Said> {
    match located(l, path) {
        Some((_, steps)) => steps,
        None => Seq::empty(),
    }
}

/// Whether an input has a column by now.
pub(super) open spec fn has(input: Input, name: Text) -> bool {
    if input.source is Stage {
        input.table.has(name)
    } else {
        input.sets(name)
    }
}

/// What the column `name` of an input is named above the join, if there is one
/// (`Lowering::carried`).
pub(super) open spec fn carried_name(l: Lowering, input: int, name: Text) -> Text {
    if 0 <= input < l.inputs@.len() && l.inputs@.len() > 1 && !"$ph."@.is_prefix_of(name) {
        l.inputs@[input].shown@ + "."@ + name
    } else {
        name
    }
}

/// The term that reads the column `name` of an input where `ctx` stands
/// (`Lowering::named`).
pub(super) open spec fn read_term(l: Lowering, input: int, name: Text, ctx: Ctx) -> means::Term {
    means::Term::Field(
        if ctx is Below {
            name
        } else {
            carried_name(l, input, name)
        },
        match ctx {
            Ctx::Where { right } => Some(
                if input == right {
                    "right"@
                } else {
                    "left"@
                },
            ),
            _ => None,
        },
    )
}

/// Whether the source names its events' id and time itself.
pub(super) open spec fn names_itself(source: Source) -> bool {
    source is Events
}

/// Whether the rows of an input come from where the meaning says.
pub(super) open spec fn comes_from(source: Source, from: From) -> bool {
    match source {
        Source::Events => from is Events,
        Source::Graph => from is Graph,
        Source::Detections => from is Detections,
        Source::Table(name) => from == From::Table(name@),
        Source::Stage(name) => from == From::Stage(name@),
    }
}

/// Whether a column of a stage is a bound of its window.
pub(super) open spec fn is_bound_of(l: Lowering, source: Source, written: Text) -> bool {
    &&& written == "window_start"@ || written == "window_end"@
    &&& source matches Source::Stage(name) && l.stages.at(name@) matches Some(stage)
        && stage.window is Some
}

/// Whether the row has the value of one path, where an input has its column;
/// of a column read whole, the list.
pub(super) open spec fn path_fits(
    l: Lowering,
    ctx: Ctx,
    q: Asked,
    w: World,
    at: Scope,
    path: Path,
    all: bool,
) -> bool {
    match located(l, path) {
        Some((i, steps)) => {
            let source = l.inputs@[i].source;
            let name = read_name(steps, all);
            !(source is Stage) && !(names_itself(source) && own_name(written_as(steps)) is Some)
                && has(l.inputs@[i], name) ==> gives(
                w,
                read_term(l, i, name, ctx),
                at,
                if all && ends_repeated(steps) {
                    Value::List(whole(q, path))
                } else {
                    field_value(q, path)
                },
            )
        },
        None => true,
    }
}

/// The same of a stage's column. A bound of its window is a time, of which the
/// path means the whole seconds.
pub(super) open spec fn stage_fits(
    l: Lowering,
    ctx: Ctx,
    q: Asked,
    w: World,
    at: Scope,
    path: Path,
) -> bool {
    match located(l, path) {
        Some((i, steps)) => {
            let source = l.inputs@[i].source;
            let name = written_as(steps);
            source is Stage && has(l.inputs@[i], name) ==> if is_bound_of(l, source, name) {
                exists|time: int| #[trigger]
                    gives(w, read_term(l, i, name, ctx), at, Value::Time(time)) && field_value(
                        q,
                        path,
                    ) == Value::Int(time / second())
            } else {
                gives(w, read_term(l, i, name, ctx), at, field_value(q, path))
            }
        },
        None => true,
    }
}

/// Whether the row has, under the names that `ctx` reads, the value of every
/// path whose column an input has by now.
pub(super) open spec fn fits_paths(l: Lowering, ctx: Ctx, q: Asked, w: World, at: Scope) -> bool {
    forall|path: Path, all: bool| #[trigger] path_fits(l, ctx, q, w, at, path, all)
}

/// The same of a stage's columns.
pub(super) open spec fn fits_stages(l: Lowering, ctx: Ctx, q: Asked, w: World, at: Scope) -> bool {
    forall|path: Path| #[trigger] stage_fits(l, ctx, q, w, at, path)
}

/// The same of a data table's columns.
pub(super) open spec fn fits_tables(l: Lowering, ctx: Ctx, q: Asked, w: World, at: Scope) -> bool {
    forall|table: Text, name: Text|
        #![trigger column_value(q, table, name)]
        input_of(l, "%"@ + table) matches Some(i) ==> has(l.inputs@[i], name) ==> gives(
            w,
            read_term(l, i, name, ctx),
            at,
            column_value(q, table, name),
        )
}

/// Whether a source's rows have the module's `$id` and `$time`.
pub(super) open spec fn has_own(source: Source) -> bool {
    source is Events || source is Detections
}

/// The row has the id and the time of each event under the source's own names,
/// which are columns of the source.
pub(super) open spec fn fits_own(l: Lowering, ctx: Ctx, q: Asked, w: World, at: Scope) -> bool {
    forall|i: int, name: Text|
        #![trigger read_term(l, i, name, ctx)]
        0 <= i < l.inputs@.len() && has_own(l.inputs@[i].source) && (name == "$id"@ || name
            == "$time"@) ==> gives(
            w,
            read_term(l, i, name, ctx),
            at,
            looked(record(seen(q, l.inputs@[i].var@)), name),
        )
}

/// The input whose column a placeholder is read from where `ctx` stands.
pub(super) open spec fn placeholder_input(found: Placeholder, ctx: Ctx) -> int {
    match ctx {
        Ctx::Below(one) => one as int,
        Ctx::Where { right } if found.inputs@.contains(right) => right as int,
        _ => if found.inputs@.len() > 0 {
            found.inputs@[0] as int
        } else {
            0
        },
    }
}

/// Whether a variable is read as a column of its own name: an outcome where it
/// has its value, and a `match` variable of the groups.
pub(super) open spec fn result_column(l: Lowering, name: Text, ctx: Ctx) -> bool {
    ||| l.outcomes.has(name) && (ctx is Grouped || (l.rows && l.defined.at(name) is Some))
    ||| l.placeholders.at(name) is Some && ctx is Grouped && l.keys.has(name)
}

/// Whether a variable is read as the column of a placeholder.
pub(super) open spec fn placeholder_column(l: Lowering, name: Text, ctx: Ctx) -> bool {
    &&& !result_column(l, name, ctx)
    &&& !(ctx is Grouped)
    &&& l.placeholders.at(name) is Some
}

/// The same of the variables that are read as columns.
pub(super) open spec fn fits_variables(
    l: Lowering,
    ctx: Ctx,
    q: Asked,
    w: World,
    at: Scope,
) -> bool {
    &&& forall|name: Text| #[trigger]
        result_column(l, name, ctx) ==> gives(w, means::Term::Field(name, None), at, held(q, name))
    &&& forall|name: Text| #[trigger]
        placeholder_column(l, name, ctx) ==> gives(
            w,
            read_term(l, placeholder_input(l.placeholders.at(name)->0, ctx), "$ph."@ + name, ctx),
            at,
            held(q, name),
        )
}

/// The column that has the number of a `#` variable.
pub(super) open spec fn count_column(name: Text) -> Text {
    "$count."@ + name
}

/// In the groups, the row has the number of each `#` variable.
pub(super) open spec fn fits_counts(ctx: Ctx, q: Asked, w: World, at: Scope) -> bool {
    ctx is Grouped ==> forall|name: Text|
        #![trigger counted(q, name)]
        gives(w, means::Term::Field(count_column(name), None), at, counted(q, name))
}

/// The host answers a box as the meaning says the vendor does, by its name and
/// what it is told, and does not fail.
pub(super) open spec fn answers_boxes(q: Asked, w: World) -> bool {
    forall|ask: Ask|
        ask.inputs.len() == 0 ==> #[trigger] (w.env.boxes)(ask) == Reply::Gives(
            (q.said)(ask.call.name, ask.args),
        )
}

/// Whether a part is asked of what a place of the module sees: the same
/// answers, run and query, each variable's rows from where the meaning says,
/// and under each column that the lowering reads the value that the meaning
/// gives for it.
pub(super) open spec fn fits(l: Lowering, ctx: Ctx, q: Asked, w: World, at: Scope) -> bool {
    &&& q.env == w.env
    &&& q.own == w.module.tokenizers
    &&& q.now == w.run.now
    &&& q.search == l.search
    &&& q.grouped == (ctx is Grouped)
    &&& q.query == l.session.source()
    &&& answers_boxes(q, w)
    &&& fits_counts(ctx, q, w, at)
    &&& l.profile.says().language == "yaral"@
    &&& forall|i: int|
        0 <= i < l.inputs@.len() ==> comes_from(
            (#[trigger] l.inputs@[i]).source,
            seen(q, l.inputs@[i].var@).from,
        )
    &&& fits_paths(l, ctx, q, w, at)
    &&& fits_stages(l, ctx, q, w, at)
    &&& fits_tables(l, ctx, q, w, at)
    &&& fits_own(l, ctx, q, w, at)
    &&& fits_variables(l, ctx, q, w, at)
}

/// Whether a lowering is the one it was, with every column it had and maybe
/// more.
pub(super) open spec fn grows(was: Lowering, is: Lowering) -> bool {
    &&& is.session.source() == was.session.source()
    &&& is.search == was.search
    &&& is.profile == was.profile
    &&& is.placeholders == was.placeholders
    &&& is.stages == was.stages
    &&& is.outcomes == was.outcomes
    &&& is.defined == was.defined
    &&& is.rows == was.rows
    &&& is.keys == was.keys
    &&& is.optional == was.optional
    &&& is.matched == was.matched
    &&& is.quantified == was.quantified
    &&& is.inputs@.len() == was.inputs@.len()
    &&& forall|i: int|
        0 <= i < was.inputs@.len() ==> input_grows(was.inputs@[i], #[trigger] is.inputs@[i])
}

/// The same of one input.
pub(super) open spec fn input_grows(was: Input, is: Input) -> bool {
    &&& is.var == was.var
    &&& is.shown == was.shown
    &&& is.source == was.source
    &&& forall|name: Text| #[trigger] has(was, name) ==> has(is, name)
}

/// The variable of each input is what it was, so each is found where it was.
pub(super) proof fn lemma_same_input(was: Seq<Input>, is: Seq<Input>, variable: Text, from: int)
    requires
        is.len() == was.len(),
        forall|i: int| 0 <= i < was.len() ==> (#[trigger] is[i]).var == was[i].var,
    ensures
        input_from(is, variable, from) == input_from(was, variable, from),
        input_from(was, variable, from) matches Some(i) ==> 0 <= i < was.len(),
    decreases was.len() - from,
{
    if 0 <= from < was.len() {
        assert(is[from].var == was[from].var);
        lemma_same_input(was, is, variable, from + 1);
    }
}

/// A path is located in a lowering that has grown where it was.
pub(super) proof fn lemma_same_located(was: Lowering, is: Lowering, path: Path)
    requires
        grows(was, is),
    ensures
        located(is, path) == located(was, path),
{
    assert forall|i: int| 0 <= i < was.inputs@.len() implies (#[trigger] is.inputs@[i]).var
        == was.inputs@[i].var by {
        assert(input_grows(was.inputs@[i], is.inputs@[i]));
    }
    lemma_same_input(was.inputs@, is.inputs@, path.of@, 0);
    if let Some(i) = input_of(was, path.of@) {
        assert(input_grows(was.inputs@[i], is.inputs@[i]));
    }
}

/// What fits more columns fits fewer.
pub(super) proof fn lemma_fits_fewer(
    was: Lowering,
    is: Lowering,
    ctx: Ctx,
    q: Asked,
    w: World,
    at: Scope,
)
    requires
        grows(was, is),
        fits(is, ctx, q, w, at),
    ensures
        fits(was, ctx, q, w, at),
{
    assert forall|i: int| 0 <= i < was.inputs@.len() implies (#[trigger] is.inputs@[i]).var
        == was.inputs@[i].var by {
        assert(input_grows(was.inputs@[i], is.inputs@[i]));
    }
    assert forall|variable: Text| #[trigger]
        input_of(was, variable) == input_of(is, variable) && (input_of(was, variable) matches Some(
            i,
        ) ==> 0 <= i < was.inputs@.len()) by {
        lemma_same_input(was.inputs@, is.inputs@, variable, 0);
    }
    assert forall|i: int, name: Text, c: Ctx| #[trigger]
        read_term(was, i, name, c) == read_term(is, i, name, c) by {
        if 0 <= i < was.inputs@.len() {
            assert(input_grows(was.inputs@[i], is.inputs@[i]));
        }
    }
    assert forall|i: int| 0 <= i < was.inputs@.len() implies comes_from(
        (#[trigger] was.inputs@[i]).source,
        seen(q, was.inputs@[i].var@).from,
    ) by {
        assert(input_grows(was.inputs@[i], is.inputs@[i]));
        assert(comes_from(is.inputs@[i].source, seen(q, is.inputs@[i].var@).from));
    }
    assert forall|path: Path, all: bool| #[trigger] path_fits(was, ctx, q, w, at, path, all) by {
        assert(path_fits(is, ctx, q, w, at, path, all));
        lemma_same_located(was, is, path);
        assert(input_of(was, path.of@) == input_of(is, path.of@));
        if let Some((i, steps)) = located(was, path) {
            assert(input_grows(was.inputs@[i], is.inputs@[i]));
            let name = read_name(steps, all);
            assert(read_term(was, i, name, ctx) == read_term(is, i, name, ctx));
        }
    }
    assert forall|path: Path| #[trigger] stage_fits(was, ctx, q, w, at, path) by {
        assert(stage_fits(is, ctx, q, w, at, path));
        lemma_same_located(was, is, path);
        assert(input_of(was, path.of@) == input_of(is, path.of@));
        if let Some((i, steps)) = located(was, path) {
            assert(input_grows(was.inputs@[i], is.inputs@[i]));
            let name = written_as(steps);
            assert(read_term(was, i, name, ctx) == read_term(is, i, name, ctx));
        }
    }
    assert(fits_tables(was, ctx, q, w, at)) by {
        assert forall|table: Text, name: Text|
            #![trigger column_value(q, table, name)]
            input_of(was, "%"@ + table) is Some && has(
                was.inputs@[input_of(was, "%"@ + table)->0],
                name,
            ) implies gives(
            w,
            read_term(was, input_of(was, "%"@ + table)->0, name, ctx),
            at,
            column_value(q, table, name),
        ) by {
            let i = input_of(was, "%"@ + table)->0;
            assert(input_of(is, "%"@ + table) == Some(i));
            assert(input_grows(was.inputs@[i], is.inputs@[i]));
            assert(read_term(was, i, name, ctx) == read_term(is, i, name, ctx));
        }
    }
    assert(fits_own(was, ctx, q, w, at)) by {
        assert forall|i: int, name: Text|
            #![trigger read_term(was, i, name, ctx)]
            0 <= i < was.inputs@.len() && has_own(was.inputs@[i].source) && (name == "$id"@ || name
                == "$time"@) implies gives(
            w,
            read_term(was, i, name, ctx),
            at,
            looked(record(seen(q, was.inputs@[i].var@)), name),
        ) by {
            assert(input_grows(was.inputs@[i], is.inputs@[i]));
            assert(read_term(was, i, name, ctx) == read_term(is, i, name, ctx));
        }
    }
    assert(fits_variables(was, ctx, q, w, at)) by {
        assert forall|name: Text| #[trigger] result_column(was, name, ctx) implies gives(
            w,
            means::Term::Field(name, None),
            at,
            held(q, name),
        ) by {
            assert(result_column(is, name, ctx));
        }
        assert forall|name: Text| #[trigger] placeholder_column(was, name, ctx) implies gives(
            w,
            read_term(
                was,
                placeholder_input(was.placeholders.at(name)->0, ctx),
                "$ph."@ + name,
                ctx,
            ),
            at,
            held(q, name),
        ) by {
            assert(placeholder_column(is, name, ctx));
            let i = placeholder_input(was.placeholders.at(name)->0, ctx);
            assert(read_term(was, i, "$ph."@ + name, ctx) == read_term(is, i, "$ph."@ + name, ctx));
        }
    }
}

} // verus!
