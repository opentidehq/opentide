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
use opentide_semantics::canonical::get;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Ask, Reply, Scope, Stop};
#[cfg(verus_keep_ghost)]
use opentide_semantics::formed::admits;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{World, term};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::spelled::lemma_field;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::second;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value, column, one};
#[cfg(verus_keep_ghost)]
use opentide_yaral::reading::{Call, Path};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::fields::{Input, Raw, Source, typed_by_steps};
#[cfg(verus_keep_ghost)]
use super::gathering::{gathers_fields, group_column, group_fits, lemma_same_group};
#[cfg(verus_keep_ghost)]
use super::listed::{lists_of, picks};
#[cfg(verus_keep_ghost)]
use super::meaning::asked::{Asked, Defined, From, Root, Seen, Step, Typing, defined, untyped};
#[cfg(verus_keep_ghost)]
use super::meaning::fields::{
    column_value, field_value, in_copy, list_at, looked, or_zero, own_column, prefix, read_at,
    record, root_of, rootless, seconds_of, seen, start, step_of, steps_of, typed_after, whole,
};
#[cfg(verus_keep_ghost)]
use super::meaning::{counted, held};
#[cfg(verus_keep_ghost)]
use super::parts::takes_list_of;
#[cfg(verus_keep_ghost)]
use super::spelled::unique::{
    lemma_spelled_not_dollar, lemma_spelled_unique, lemma_walked_text, lemma_walked_view,
    reader_name, reader_steps, spelled,
};
#[cfg(verus_keep_ghost)]
use super::spelled::{
    Said, below_root, ends_repeated, own_name, read_name, walked, without_graph, written_as,
};
#[cfg(verus_keep_ghost)]
use super::{Ctx, Lowering, Placeholder};
#[cfg(verus_keep_ghost)]
use crate::form::Aggregate;
#[cfg(verus_keep_ghost)]
use crate::profile::{LowersSays, Profile};
#[cfg(verus_keep_ghost)]
use crate::told::filled::single::{DEEP, reads_lists_at, some_reads_lists};
#[cfg(verus_keep_ghost)]
use crate::told::filled::{elsewhere, tidy, tidy_test};
#[cfg(verus_keep_ghost)]
use crate::told::{alike, gives, lemma_plain_gives};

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

/// The type that the schema gives what the lowering reads of a path.
pub(super) open spec fn read_typing(l: Lowering, path: Path) -> Typing {
    match input_of(l, path.of@) {
        Some(i) => typed_by_steps(
            source_root(l.inputs@[i].source, path.steps@),
            if path.of@.len() == 0 {
                below_root(path.steps@)
            } else {
                without_graph(l.inputs@[i].source is Graph, below_root(path.steps@))
            },
        ),
        None => untyped(),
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

/// Whether an input is one that a row of `ctx` reads: under `Below(one)` the row
/// is that of the one input, whose columns have no prefix, so no other input has
/// a column in it. The row of a group has the keys, the outcomes and the counts, and no
/// input's column.
pub(super) open spec fn here(ctx: Ctx, input: int) -> bool {
    match ctx {
        Ctx::Below(one) => input == one as int,
        Ctx::Grouped => false,
        _ => true,
    }
}

/// Whether such an input has a row here. In the `where` of a join the later inputs of the joins
/// have none yet: `q` is asked of the events so far, and has none of theirs. Above the joins
/// each event is there but one that may be absent, whose columns say so, and a key of a join is
/// read above them of the rows of one side, which have the columns of that side alone.
pub(super) open spec fn stands_here(l: Lowering, ctx: Ctx, q: Asked, input: int) -> bool {
    here(ctx, input) && match ctx {
        Ctx::Where { .. } => seen(q, l.inputs@[input].var@).there,
        Ctx::Above => seen(q, l.inputs@[input].var@).there || l.optional@.contains(input as usize),
        _ => true,
    }
}

/// What a column that holds a list is read as: a list of one value is that value, as in
/// each term of a module.
pub(super) open spec fn listing(items: Seq<Value>) -> Value {
    one(Value::List(items))
}

/// A column with a list is read so, also with one element.
pub(super) proof fn lemma_listing(w: World, name: Text, at: Scope, items: Seq<Value>)
    requires
        column(Value::Map(at.row), name) == Value::List(items),
    ensures
        gives(w, means::Term::Field(name, None), at, listing(items)),
{
    lemma_plain_gives(w, means::Term::Field(name, None), at, listing(items));
}

/// What a path is worth in a column that is read as `steps` say: the list of
/// its repeated field where the column is the whole list, else its value.
pub(super) open spec fn path_value(q: Asked, path: Path, all: bool, steps: Seq<Said>) -> Value {
    if all && ends_repeated(steps) {
        listing(whole(q, path))
    } else {
        field_value(q, path)
    }
}

/// The steps of a path are those that the reader makes: a name is of letters,
/// digits and `_`, so it holds no dot and no bracket.
pub(super) open spec fn reader_path(path: Path) -> bool {
    reader_steps(steps_of(path))
}

/// The source that the paths of a variable are read from where they name none.
pub(super) open spec fn own_root(source: Source) -> Root {
    source_root(source, Seq::empty())
}

/// Whether a path names no source other than its variable's own, as `$g.graph.x`
/// does of an entity and `$e.udm.x` of an event.
pub(super) open spec fn rooted(l: Lowering, path: Path) -> bool {
    input_of(l, path.of@) matches Some(i) ==> (prefix(steps_of(path)) matches Some(root) ==> root
        == own_root(l.inputs@[i].source))
}

/// Whether the lowering leaves the steps behind the source's name as they are:
/// it takes a `graph.` away from an entity's path once more.
pub(super) open spec fn unstripped(l: Lowering, path: Path) -> bool {
    input_of(l, path.of@) matches Some(i) ==> (path.of@.len() == 0 || without_graph(
        l.inputs@[i].source is Graph,
        below_root(path.steps@),
    ) == below_root(path.steps@))
}

/// The paths that `fits` speaks of: those that the reader makes, that name no
/// source of their own, and whose steps the lowering keeps. Two of them that
/// one column serves have one value (`lemma_one_column_one_value`), which no
/// path outside this has: `$e.principal.hostname` and a path of the one name
/// `principal.hostname` share a column and not a zero value.
pub(super) open spec fn plain(l: Lowering, path: Path) -> bool {
    &&& reader_path(path)
    &&& rooted(l, path)
    &&& unstripped(l, path)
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
    plain(l, path) ==> (match located(l, path) {
        Some((i, steps)) => {
            let source = l.inputs@[i].source;
            let name = read_name(steps, all);
            stands_here(l, ctx, q, i) && !(source is Stage) && !(names_itself(source) && own_name(
                written_as(steps),
            ) is Some) && has(l.inputs@[i], name) ==> gives(
                w,
                read_term(l, i, name, ctx),
                at,
                path_value(q, path, all, steps),
            )
        },
        None => true,
    })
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
    plain(l, path) ==> (match located(l, path) {
        Some((i, steps)) => {
            let source = l.inputs@[i].source;
            let name = written_as(steps);
            stands_here(l, ctx, q, i) && source is Stage && has(l.inputs@[i], name)
                ==> if is_bound_of(l, source, name) {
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
    })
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
        input_of(l, "%"@ + table) matches Some(i) ==> stands_here(l, ctx, q, i) ==> has(
            l.inputs@[i],
            name,
        ) ==> gives(w, read_term(l, i, name, ctx), at, column_value(q, table, name))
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
        0 <= i < l.inputs@.len() && stands_here(l, ctx, q, i) && has_own(l.inputs@[i].source) && (
        name == "$id"@ || name == "$time"@) ==> gives(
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

/// Whether the groups have the number of a `#` variable by now.
pub(super) open spec fn has_counted(l: Lowering, name: Text) -> bool {
    counts_one(l.counts@, name)
}

/// Whether one of some counts is of a variable.
pub(super) open spec fn counts_one(counts: Seq<(String, Aggregate)>, name: Text) -> bool {
    exists|k: int| 0 <= k < counts.len() && (#[trigger] counts[k]).0@ == name
}

/// In the groups, the row has the number of each `#` variable that the lowering counts.
pub(super) open spec fn fits_counts(l: Lowering, ctx: Ctx, q: Asked, w: World, at: Scope) -> bool {
    ctx is Grouped ==> forall|name: Text|
        #![trigger counted(q, name)]
        has_counted(l, name) ==> gives(
            w,
            means::Term::Field(count_column(name), None),
            at,
            counted(q, name),
        )
}

/// The host answers a box as the meaning says the vendor does, by its name and
/// what it is told, and does not fail. A box that says what its answer meets is
/// left out: the vendor's answer need not meet it, and then no host would fit.
pub(super) open spec fn answers_boxes(q: Asked, w: World) -> bool {
    forall|ask: Ask|
        ask.inputs.len() == 0 && ask.call.holds is None ==> #[trigger] (w.env.boxes)(ask)
            == Reply::Gives((q.said)(ask.call.name, ask.args))
}

/// What the profile's row of a function says that it is, in the words of the meaning.
pub(super) open spec fn row_says(profile: Profile, name: Text) -> Option<Defined> {
    if profile.says().rows.contains_key(("function"@, name)) {
        Some(
            match profile.says().rows[("function"@, name)].lowers {
                LowersSays::Term(t) => Defined::Value(t),
                LowersSays::Test(t) => Defined::Test(t),
                LowersSays::Box(_) => Defined::Vendor,
                LowersSays::Code(_) => Defined::Here,
                LowersSays::Nothing(_) => Defined::Nothing,
            },
        )
    } else {
        None
    }
}

/// What the profile's data is taken to be: the row of each function is what the
/// meaning names (`defined`), and one that is an expression or a test is one that
/// [`crate::told::filled`] covers and gives nothing of its own without an argument. One of a
/// function of arrays asks for its lists only where a list is read
/// ([`crate::told::filled::single`]). A test of the profile reads this of them all.
#[verifier::opaque]
pub(super) open spec fn rows_hold(profile: Profile) -> bool {
    forall|name: Text|
        {
            &&& #[trigger] defined(name) == row_says(profile, name)
            &&& defined(name) matches Some(Defined::Value(t)) ==> tidy(t) && get(t, "row"@) is None
                && profile.says().rows[("function"@, name)].absent is None
            &&& defined(name) matches Some(Defined::Test(t)) ==> tidy_test(t)
            &&& takes_list_of(name) ==> {
                &&& defined(name) matches Some(Defined::Value(t)) ==> reads_lists_at(
                    t,
                    lists_of(name),
                    picks(name),
                    DEEP as nat,
                )
                &&& defined(name) matches Some(Defined::Test(t)) ==> some_reads_lists(
                    t,
                    lists_of(name),
                    picks(name),
                    DEEP as nat,
                )
            }
        }
}

/// The lowerings that the proofs speak of: of this profile, and not under an `any`
/// or `all`, whose element stands for the path.
pub(super) open spec fn proved_in(l: Lowering) -> bool {
    l.quantified is None && rows_hold(*l.profile)
}

/// Whether a part is asked of what a place of the module sees: nothing was too large
/// for it, the same answers, run and query, each variable's rows from where the meaning says,
/// and under each column that the lowering reads the value that the meaning
/// gives for it.
pub(super) open spec fn fits(l: Lowering, ctx: Ctx, q: Asked, w: World, at: Scope) -> bool {
    &&& q.env == w.env
    &&& q.own == w.module.tokenizers
    &&& q.now == w.run.now
    &&& q.search == l.search
    &&& q.grouped == (ctx is Grouped)
    &&& q.query == l.session.source()
    &&& l.session.large().len() == 0
    &&& admits(w.module, w.env)
    &&& answers_boxes(q, w)
    &&& fits_counts(l, ctx, q, w, at)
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
    &&& fits_groups(l, ctx, q, w, at)
}

/// The row has the value of its copy under the column of every `group` that an input has.
pub(super) open spec fn fits_groups(l: Lowering, ctx: Ctx, q: Asked, w: World, at: Scope) -> bool {
    forall|call: Call| #[trigger] group_fits(l, ctx, q, w, at, call)
}

/// A column has one value whatever the elements are.
proof fn lemma_column_stays(
    w: World,
    name: Text,
    side: Option<Text>,
    at: Scope,
    here: Scope,
    v: Value,
)
    requires
        elsewhere(here, at),
        gives(w, means::Term::Field(name, side), at, v),
    ensures
        gives(w, means::Term::Field(name, side), here, v),
{
    reveal(gives);
    broadcast use lemma_field;

    assert(alike(at, at));
    let x = means::Term::Field(name, side);
    assert(term(w, x, at) == Ok::<Value, Stop>(v));
    assert forall|there: Scope| #[trigger] alike(there, here) implies (term(w, x, there) matches Ok(
        u,
    ) && u == v) by {}
}

/// What fits a place fits every other that differs from it in its elements alone.
pub(super) proof fn lemma_fits_elsewhere(
    l: Lowering,
    ctx: Ctx,
    q: Asked,
    w: World,
    at: Scope,
    here: Scope,
)
    requires
        fits(l, ctx, q, w, at),
        elsewhere(here, at),
    ensures
        fits(l, ctx, q, w, here),
{
    assert forall|name: Text, side: Option<Text>, v: Value| #[trigger]
        gives(w, means::Term::Field(name, side), at, v) implies gives(
        w,
        means::Term::Field(name, side),
        here,
        v,
    ) by {
        lemma_column_stays(w, name, side, at, here, v);
    }
    assert forall|path: Path, all: bool| #[trigger] path_fits(l, ctx, q, w, here, path, all) by {
        assert(path_fits(l, ctx, q, w, at, path, all));
    }
    assert forall|path: Path| #[trigger] stage_fits(l, ctx, q, w, here, path) by {
        assert(stage_fits(l, ctx, q, w, at, path));
    }
    assert forall|call: Call| #[trigger] group_fits(l, ctx, q, w, here, call) by {
        assert(group_fits(l, ctx, q, w, at, call));
    }
}

/// Whether a lowering is the one it was, with every column it had and maybe
/// more, and under the same `any` or `all`.
pub(super) open spec fn grows(was: Lowering, is: Lowering) -> bool {
    widens(was, is) && is.quantified == was.quantified
}

/// The same under any `any` or `all`, which what fits a lowering does not depend on.
pub(super) open spec fn widens(was: Lowering, is: Lowering) -> bool {
    &&& is.session.source() == was.session.source()
    &&& is.session.large().len() >= was.session.large().len()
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
    &&& forall|name: Text| #[trigger] has_counted(was, name) ==> has_counted(is, name)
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
        widens(was, is),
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
        widens(was, is),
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
        lemma_same_plain(was, is, path);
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
        lemma_same_plain(was, is, path);
        assert(input_of(was, path.of@) == input_of(is, path.of@));
        if let Some((i, steps)) = located(was, path) {
            assert(input_grows(was.inputs@[i], is.inputs@[i]));
            let name = written_as(steps);
            assert(read_term(was, i, name, ctx) == read_term(is, i, name, ctx));
        }
    }
    assert forall|call: Call| #[trigger] group_fits(was, ctx, q, w, at, call) by {
        assert(group_fits(is, ctx, q, w, at, call));
        if gathers_fields(call) {
            lemma_same_group(was, is, ctx, q, call);
            let variable = Seq::<char>::empty();
            assert(input_of(was, variable) == input_of(is, variable));
            if let Some(i) = input_of(was, variable) {
                assert(input_grows(was.inputs@[i], is.inputs@[i]));
                let name = group_column(was, call);
                assert(read_term(was, i, name, ctx) == read_term(is, i, name, ctx));
            }
        }
    }
    assert(fits_tables(was, ctx, q, w, at)) by {
        assert forall|table: Text, name: Text|
            #![trigger column_value(q, table, name)]
            input_of(was, "%"@ + table) is Some && stands_here(
                was,
                ctx,
                q,
                input_of(was, "%"@ + table)->0,
            ) && has(was.inputs@[input_of(was, "%"@ + table)->0], name) implies gives(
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
            0 <= i < was.inputs@.len() && stands_here(was, ctx, q, i) && has_own(
                was.inputs@[i].source,
            ) && (name == "$id"@ || name == "$time"@) implies gives(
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
            if 0 <= i < was.inputs@.len() {
                assert(input_grows(was.inputs@[i], is.inputs@[i]));
            }
            assert(read_term(was, i, "$ph."@ + name, ctx) == read_term(is, i, "$ph."@ + name, ctx));
        }
    }
}

/// The input that a variable is found at has that variable.
pub(super) proof fn lemma_input_named(l: Lowering, variable: Text)
    ensures
        input_of(l, variable) matches Some(i) ==> 0 <= i < l.inputs@.len() && l.inputs@[i].var@
            == variable,
{
    lemma_input_named_from(l.inputs@, variable, 0);
}

/// The same behind a place.
proof fn lemma_input_named_from(inputs: Seq<Input>, variable: Text, from: int)
    ensures
        input_from(inputs, variable, from) matches Some(i) ==> 0 <= i < inputs.len()
            && inputs[i].var@ == variable,
    decreases inputs.len() - from,
{
    if 0 <= from < inputs.len() {
        lemma_input_named_from(inputs, variable, from + 1);
    }
}

/// A path is plain in a lowering that has grown where it was.
pub(super) proof fn lemma_same_plain(was: Lowering, is: Lowering, path: Path)
    requires
        widens(was, is),
    ensures
        plain(is, path) == plain(was, path),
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

/// What the steps of a path are worth where the source names the column itself:
/// the event's id and time, in the steps behind the source's name.
pub(super) open spec fn own_under(from: From, root: Root, under: Seq<Step>) -> Option<Text> {
    if from is Events && root is Udm && under.len() == 2 && under[0] == Step::Name("metadata"@) {
        if under[1] == Step::Name("id"@) {
            Some("$id"@)
        } else if under[1] == Step::Name("event_timestamp"@) {
            Some("$time"@)
        } else {
            None
        }
    } else {
        None
    }
}

/// What a path reads, as the event of its variable, the source it is read in and
/// the steps behind the source's name give it (`field_value` of a path that is
/// no stage's column).
pub(super) open spec fn value_under(q: Asked, of: Seen, root: Root, under: Seq<Step>) -> Value {
    match own_under(of.from, root, under) {
        Some(name) => or_zero(q, typed_after(start(root), under), looked(record(of), name)),
        None => if under.len() > 1 && under.last() == Step::Name("seconds"@) && typed_after(
            start(root),
            under.drop_last(),
        ) == Typing::Message("google.protobuf.Timestamp"@) {
            match own_under(of.from, root, under.drop_last()) {
                Some(name) => seconds_of(looked(record(of), name)),
                None => {
                    let raw = in_copy(
                        of.copy,
                        start(root),
                        record(of),
                        Seq::empty(),
                        Seq::empty(),
                        under,
                    );
                    if !(raw is Missing) {
                        raw
                    } else {
                        seconds_of(read_at(q, of, root, under.drop_last()))
                    }
                },
            }
        } else {
            read_at(q, of, root, under)
        },
    }
}

/// Without its last step the steps have the source and the steps below it that
/// the whole has, less the last.
proof fn lemma_drop_last_root(from: From, steps: Seq<Step>)
    requires
        rootless(steps).len() > 1,
    ensures
        root_of(from, steps.drop_last()) == root_of(from, steps),
        rootless(steps.drop_last()) == rootless(steps).drop_last(),
{
    let dl = steps.drop_last();
    assert(steps.len() > 1);
    if prefix(steps) is Some {
        assert(steps.len() > 2);
        assert(dl[0] == steps[0]);
        assert(prefix(dl) == prefix(steps));
        assert(rootless(dl) =~= rootless(steps).drop_last());
    } else {
        if dl.len() > 1 {
            assert(dl[0] == steps[0]);
            assert(prefix(dl) == prefix(steps));
        }
        assert(prefix(dl) is None);
        assert(rootless(dl) =~= rootless(steps).drop_last());
    }
}

/// The value of a path that is no stage's, and its list, are the ones that
/// `value_under` and `list_at` give for its source and the steps behind it.
pub(super) proof fn lemma_value_under(q: Asked, path: Path)
    requires
        !(seen(q, path.of@).from is Stage),
    ensures
        field_value(q, path) == value_under(
            q,
            seen(q, path.of@),
            root_of(seen(q, path.of@).from, steps_of(path)),
            rootless(steps_of(path)),
        ),
        whole(q, path) == list_at(
            q,
            seen(q, path.of@),
            root_of(seen(q, path.of@).from, steps_of(path)),
            rootless(steps_of(path)),
        ),
{
    let of = seen(q, path.of@);
    let steps = steps_of(path);
    let root = root_of(of.from, steps);
    let under = rootless(steps);
    assert(own_column(of.from, steps) == own_under(of.from, root, under));
    if under.len() > 1 {
        lemma_drop_last_root(of.from, steps);
        assert(own_column(of.from, steps.drop_last()) == own_under(
            of.from,
            root,
            under.drop_last(),
        ));
    }
}

/// The rest of a path's steps is read by the reader too.
proof fn lemma_reader_rootless(steps: Seq<Step>)
    requires
        reader_steps(steps),
    ensures
        reader_steps(rootless(steps)),
{
    if prefix(steps) is Some {
        assert forall|i: int| 0 <= i < rootless(steps).len() implies (#[trigger] rootless(
            steps,
        )[i] matches Step::Name(name) ==> reader_name(name)) by {
            assert(rootless(steps)[i] == steps[i + 1]);
        }
    }
}

/// A column that two paths of one variable share has one value, where each is
/// plain and the column is read as each says: each of them is worth the same.
pub(super) proof fn lemma_one_column_one_value(
    l: Lowering,
    q: Asked,
    p: Path,
    r: Path,
    all_p: bool,
    all_r: bool,
    i: int,
    sp: Seq<Said>,
    sr: Seq<Said>,
)
    requires
        0 <= i < l.inputs@.len(),
        plain(l, p),
        plain(l, r),
        located(l, p) == Some((i, sp)),
        located(l, r) == Some((i, sr)),
        !(l.inputs@[i].source is Stage),
        comes_from(l.inputs@[i].source, seen(q, l.inputs@[i].var@).from),
        read_name(sp, all_p) == read_name(sr, all_r),
    ensures
        path_value(q, p, all_p, sp) == path_value(q, r, all_r, sr),
{
    let source = l.inputs@[i].source;
    assert(input_of(l, p.of@) == Some(i));
    assert(input_of(l, r.of@) == Some(i));
    lemma_input_named(l, p.of@);
    lemma_input_named(l, r.of@);
    let ps = steps_of(p);
    let rs = steps_of(r);
    let d = own_root(source);
    let of = seen(q, p.of@);
    assert(p.of@ == r.of@);
    assert(p.steps@.map_values(|step: Raw| step_of(step)) =~= ps);
    assert(r.steps@.map_values(|step: Raw| step_of(step)) =~= rs);
    // Both are read from the source that the variable's own paths are.
    assert(source_root(source, p.steps@) == d);
    assert(source_root(source, r.steps@) == d);
    let raw_p = below_root(p.steps@);
    let raw_r = below_root(r.steps@);
    assert(sp == walked(d, raw_p).steps);
    assert(sr == walked(d, raw_r).steps);
    assert(raw_p.map_values(|step: Raw| step_of(step)) =~= rootless(ps));
    assert(raw_r.map_values(|step: Raw| step_of(step)) =~= rootless(rs));
    lemma_reader_rootless(ps);
    lemma_reader_rootless(rs);
    lemma_walked_text(d, raw_p);
    lemma_walked_text(d, raw_r);
    lemma_spelled_not_dollar(rootless(ps));
    lemma_spelled_not_dollar(rootless(rs));
    let wp = written_as(sp);
    let wr = written_as(sr);
    assert(wp == spelled(rootless(ps)));
    assert(wr == spelled(rootless(rs)));
    // The column is the path's text, with `$element.` before it where the path
    // is unnested, and no text of a path starts with a `$`.
    let el = "$element."@;
    reveal_strlit("$element.");
    assert(el.len() > 0 && el[0] == '$');
    let ep = ends_repeated(sp) && !all_p;
    let er = ends_repeated(sr) && !all_r;
    if ep && !er {
        assert(wr.len() > 0);
        assert((el + wp)[0] == '$');
        assert(wr[0] == '$');
    }
    if er && !ep {
        assert(wp.len() > 0);
        assert((el + wr)[0] == '$');
        assert(wp[0] == '$');
    }
    assert(wp == wr) by {
        if ep && er {
            assert(wp =~= (el + wp).skip(el.len() as int));
            assert(wr =~= (el + wr).skip(el.len() as int));
        }
    }
    lemma_spelled_unique(rootless(ps), rootless(rs));
    // The same steps, from the same source, are walked alike.
    assert forall|k: int| 0 <= k < raw_p.len() implies step_of(#[trigger] raw_p[k]) == step_of(
        raw_r[k],
    ) by {
        assert(raw_p.map_values(|step: Raw| step_of(step))[k] == step_of(raw_p[k]));
        assert(raw_r.map_values(|step: Raw| step_of(step))[k] == step_of(raw_r[k]));
    }
    lemma_walked_view(d, raw_p, raw_r);
    assert(sp == sr);
    // Whether the column is the whole list is the same too.
    assert((all_p && ends_repeated(sp)) == (all_r && ends_repeated(sr))) by {
        if ends_repeated(sp) && all_p != all_r {
            assert(read_name(sp, all_p) == read_name(sp, all_r));
            if all_p {
                assert(wp == el + wp);
            } else {
                assert(el + wp == wp);
            }
            assert((el + wp).len() == el.len() + wp.len());
            assert(false);
        }
    }
    // The source of each is that of the variable.
    assert(root_of(of.from, ps) == d) by {
        assert(comes_from(source, of.from));
        assert(source_root(source, Seq::empty()) == d);
    }
    assert(root_of(of.from, rs) == d);
    lemma_value_under(q, p);
    lemma_value_under(q, r);
}

/// Whether each input is shown under a name of its own and with no dot, which is
/// how a column of one input is told from that of another above a join.
pub(super) open spec fn shown_apart(l: Lowering) -> bool {
    &&& forall|i: int, j: int|
        0 <= i < l.inputs@.len() && 0 <= j < l.inputs@.len() && i != j ==> (
        #[trigger] l.inputs@[i]).shown@ != (#[trigger] l.inputs@[j]).shown@
    &&& forall|i: int, k: int|
        0 <= i < l.inputs@.len() && 0 <= k < l.inputs@[i].shown@.len() ==> (
        #[trigger] l.inputs@[i].shown@[k]) != '.'
}

/// Two columns that the row of one place reads, of inputs it reads and by names
/// that are none of a placeholder's, are one only where they are of one input
/// and one name: under `Below` there is one input, and elsewhere the name of an
/// input before the first dot is its own. So the values that `fits` asks of two
/// columns never ask two of one.
pub(super) proof fn lemma_read_terms_apart(l: Lowering, ctx: Ctx, i: int, j: int, n: Text, m: Text)
    requires
        shown_apart(l),
        0 <= i < l.inputs@.len(),
        0 <= j < l.inputs@.len(),
        here(ctx, i),
        here(ctx, j),
        !"$ph."@.is_prefix_of(n),
        !"$ph."@.is_prefix_of(m),
        read_term(l, i, n, ctx) == read_term(l, j, m, ctx),
    ensures
        i == j,
        n == m,
{
    if !(ctx is Below) && l.inputs@.len() > 1 {
        let si = l.inputs@[i].shown@;
        let sj = l.inputs@[j].shown@;
        reveal_strlit(".");
        let dot = "."@;
        assert(dot.len() == 1 && dot[0] == '.');
        let a = si + dot + n;
        let b = sj + dot + m;
        assert(a == b);
        assert(a =~= si + (dot + n));
        assert(b =~= sj + (dot + m));
        if si.len() < sj.len() {
            assert(a[si.len() as int] == dot[0]);
            assert(b[si.len() as int] == sj[si.len() as int]);
            assert(sj[si.len() as int] != '.');
        }
        if sj.len() < si.len() {
            assert(b[sj.len() as int] == dot[0]);
            assert(a[sj.len() as int] == si[sj.len() as int]);
            assert(si[sj.len() as int] != '.');
        }
        assert(si.len() == sj.len());
        assert(si =~= a.subrange(0, si.len() as int));
        assert(sj =~= b.subrange(0, sj.len() as int));
        assert(si == sj);
        assert(n =~= a.skip((si.len() + 1) as int));
        assert(m =~= b.skip((sj.len() + 1) as int));
    }
}

/// The row of one input alone, under `Below(one)`, written without `here`: what a
/// path of that input has, what a stage's column, a data table's column and the
/// event's own id and time of it have, and the variables' columns. Nothing is
/// asked of another input's columns.
pub(super) open spec fn fits_one(l: Lowering, one: usize, q: Asked, w: World, at: Scope) -> bool {
    &&& q.env == w.env
    &&& q.own == w.module.tokenizers
    &&& q.now == w.run.now
    &&& q.search == l.search
    &&& !q.grouped
    &&& q.query == l.session.source()
    &&& l.session.large().len() == 0
    &&& admits(w.module, w.env)
    &&& answers_boxes(q, w)
    &&& l.profile.says().language == "yaral"@
    &&& forall|i: int|
        0 <= i < l.inputs@.len() ==> comes_from(
            (#[trigger] l.inputs@[i]).source,
            seen(q, l.inputs@[i].var@).from,
        )
    &&& forall|path: Path, all: bool|
        #![trigger path_fits(l, Ctx::Below(one), q, w, at, path, all)]
        plain(l, path) ==> (match located(l, path) {
            Some((i, steps)) => {
                let source = l.inputs@[i].source;
                let name = read_name(steps, all);
                i == one as int && !(source is Stage) && !(names_itself(source) && own_name(
                    written_as(steps),
                ) is Some) && has(l.inputs@[i], name) ==> gives(
                    w,
                    read_term(l, i, name, Ctx::Below(one)),
                    at,
                    path_value(q, path, all, steps),
                )
            },
            None => true,
        })
    &&& forall|path: Path|
        #![trigger stage_fits(l, Ctx::Below(one), q, w, at, path)]
        plain(l, path) ==> (match located(l, path) {
            Some((i, steps)) => {
                let source = l.inputs@[i].source;
                let name = written_as(steps);
                i == one as int && source is Stage && has(l.inputs@[i], name) ==> if is_bound_of(
                    l,
                    source,
                    name,
                ) {
                    exists|time: int| #[trigger]
                        gives(w, read_term(l, i, name, Ctx::Below(one)), at, Value::Time(time))
                            && field_value(q, path) == Value::Int(time / second())
                } else {
                    gives(w, read_term(l, i, name, Ctx::Below(one)), at, field_value(q, path))
                }
            },
            None => true,
        })
    &&& forall|table: Text, name: Text|
        #![trigger column_value(q, table, name)]
        input_of(l, "%"@ + table) matches Some(i) ==> i == one as int ==> has(l.inputs@[i], name)
            ==> gives(w, read_term(l, i, name, Ctx::Below(one)), at, column_value(q, table, name))
    &&& forall|i: int, name: Text|
        #![trigger read_term(l, i, name, Ctx::Below(one))]
        0 <= i < l.inputs@.len() && i == one as int && has_own(l.inputs@[i].source) && (name
            == "$id"@ || name == "$time"@) ==> gives(
            w,
            read_term(l, i, name, Ctx::Below(one)),
            at,
            looked(record(seen(q, l.inputs@[i].var@)), name),
        )
    &&& fits_variables(l, Ctx::Below(one), q, w, at)
    &&& fits_groups(l, Ctx::Below(one), q, w, at)
}

/// What the row of one input alone has is all that `fits` asks under `Below`:
/// the other inputs' columns are not read there (`read_term` has no prefix), so
/// asking them would ask one column for the value of each event.
pub(super) proof fn lemma_below_fits(l: Lowering, one: usize, q: Asked, w: World, at: Scope)
    requires
        fits_one(l, one, q, w, at),
    ensures
        fits(l, Ctx::Below(one), q, w, at),
{
    let ctx = Ctx::Below(one);
    assert(fits_paths(l, ctx, q, w, at)) by {
        assert forall|path: Path, all: bool| #[trigger] path_fits(l, ctx, q, w, at, path, all) by {}
    }
    assert(fits_stages(l, ctx, q, w, at)) by {
        assert forall|path: Path| #[trigger] stage_fits(l, ctx, q, w, at, path) by {}
    }
    assert(fits_tables(l, ctx, q, w, at));
    assert(fits_own(l, ctx, q, w, at));
}

} // verus!
