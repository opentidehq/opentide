//! That each row of an input fits what is asked of its event (`ordinary::rows_fit`), where the input
//! is laid by the fields of the query's text ([`relaid::is_laid`]): under each of its columns the
//! row has what the meaning reads at the path.
//!
//! The columns are those of plain fields and the lists of the repeated fields on their way, by
//! names that no two share (`unnested::lemma_column_unique`), so a path that the lowering reads from
//! one is the path that the column was set for.
//!
//! Only ghost code: a normal build has none of it.
use opentide_semantics::env::{Scope, Tuple};
use opentide_semantics::meaning::World;
use opentide_semantics::formed::admits;
use opentide_semantics::module as means;
use opentide_semantics::kept_columns::lemma_with;
use opentide_semantics::value::{
    Record, Text, Value, below, column, holds, one, over, value_at,
};
use opentide_yaral::reading::{Part, Path};
use vstd::prelude::*;

use super::beside::{beside, lemma_own_has, own_of};
use super::counts::lemma_event_of;
use super::event_rows::{
    Layout, event_shaped, is_open, laid, made, many, opens_well, reads_well, whole_of,
};
use super::fields::{Input, Raw};
use super::fed::{Fed, source_told};
use super::fits::{
    answers_boxes, comes_from, fits, fits_groups, fits_own, fits_stages, fits_tables,
    fits_variables, has, input_of, lemma_input_named, located, own_root, own_under, path_fits,
    placeholder_column, placeholder_input, plain, read_term, reader_path, source_root,
};
use super::handing::{lemma_same_end, own_value};
use super::laid::{goes_through, layout_of, message_at, opens_at, opens_for, read_through};
use super::meaning::asked::{Asked, From, Root, Step, Typing};
use super::meaning::fields::{
    elements, looked, prefix, read_at, record, rootless, seen, start, step_of,
    steps_of,
};
use super::meaning::stages::copies::Copy;
use super::meaning::held;
use super::meaning::stages::events::{Bound, Ctx as Pages, Picks, events_of, rows_of, source_of};
use super::meaning::stages::reads::variables;
use super::node_rows::{lemma_copy_fits, level_as, made_as, row_of_copy, seen_as};
use super::opened::{behind, items, last_open, raw};
use super::own::{
    lemma_first_steps, lemma_list_told, lemma_walked_repeats, names_only, of_a_time, repeated_at,
    shaped, told_of,
};
use super::own_rows::{lemma_found, lemma_own_fits};
use super::windowed::any_row;
use super::read_rows::{Reads, bare_row};
use super::relaid::{
    are_columns_of, are_steps_of, field_in, has_steps, is_column_of, is_laid, is_own, part_plain,
    path_plain, reads_of,
};
use super::spelled::unique::{
    lemma_spelled_not_dollar, lemma_spelled_unique, reader_steps, spelled,
};
use super::spelled::{below_root, ends_repeated, own_name, read_name, walked, written_as};
use super::ordinary::{
    Made, cols_of, fed_of, lemma_col_named, lemma_own_held, made_right, only, own_ask, own_held,
    row_at, rows_fit, var_of,
};
use super::sifted::pairs_with;
use super::stood::{defined, line_at, plain_lines};
use super::unnested::{
    Reading, column_of, depth_of, element_of, lemma_column_unique, level_of, readable, shaped_in,
};
use super::{Ctx, Lowering};
use crate::told::{gives, lemma_plain_gives};

verus! {

/// Whether a column is that of a plain field, or the list of a repeated field on the way of one.
pub(super) open spec fn is_told(r: Reading) -> bool {
    exists|path: Path, k: int| #[trigger]
        path_plain(path) && !is_own(path) && 0 < k <= steps_of(path).len() && r.under
            == #[trigger] steps_of(path).take(k) && (!r.list ==> k == steps_of(path).len())
}

/// Whether a column is one that a layout sets.
pub(super) open spec fn is_set_in(l: Layout, name: Text) -> bool {
    exists|d: int, i: int|
        0 <= d < l.reads.len() && 0 <= i < l.reads[d].len() && column_of(
            l.of,
            #[trigger] l.reads[d][i],
        ) == name
}

/// A list of steps among those of a field is on the way of a plain path.
proof fn lemma_step_told(read: Seq<Seq<Step>>, parts: Seq<Part>, var: Text, steps: Seq<Step>)
    requires
        are_steps_of(read, parts, var),
        read.contains(steps),
        forall|k: int| 0 <= k < parts.len() ==> part_plain(#[trigger] parts[k]),
    ensures
        exists|path: Path| #[trigger]
            path_plain(path) && !is_own(path) && steps_of(path) == steps,
{
    assert(has_steps(parts, var, steps));
    let k = choose|k: int|
        0 <= k < parts.len() && reads_of(#[trigger] parts[k], var) && steps_of(field_in(parts[k]))
            == steps;
    assert(path_plain(field_in(parts[k])));
}

/// The layout of an input that is laid by some plain parts sets the input's columns, each told.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_layout_told(input: Input, parts: Seq<Part>)
    requires
        is_laid(input, parts),
        forall|k: int| 0 <= k < parts.len() ==> part_plain(#[trigger] parts[k]),
    ensures
        ({
            let l = layout_of(input);
            &&& l.of == message_at(input.source)
            &&& laid(l)
            &&& made_as(input.depths@, l)
            &&& forall|name: Text| #[trigger] input.sets(name) ==> is_set_in(l, name)
            &&& forall|d: int, i: int|
                0 <= d < l.reads.len() && 0 <= i < l.reads[d].len() ==> is_told(
                    #[trigger] l.reads[d][i],
                )
        }),
{
    let l = layout_of(input);
    let depths = input.depths@;
    let of = message_at(input.source);
    let read = choose|read: Seq<Seq<Step>>|
        are_steps_of(read, parts, input.var@) && #[trigger] opens_for(depths, of, read)
            && are_columns_of(depths, of, read);
    assert(l.of == of && laid(l) && made_as(depths, l));
    assert forall|name: Text| #[trigger] input.sets(name) implies is_set_in(l, name) by {
        let (d, k) = choose|d: int, k: int|
            0 <= d < depths.len() && 0 <= k < depths[d].0@.len() && (
            #[trigger] depths[d].0@[k]).0@ == name;
        assert(!beside(name));
        assert(level_as(depths[d], l.of, l.reads[d], l.lists[d]));
        lemma_own_has(depths[d].0@);
        let own = own_of(depths[d].0@);
        assert(own.contains(depths[d].0@[k]));
        let i = choose|i: int| 0 <= i < own.len() && own[i] == depths[d].0@[k];
        assert(own[i].0@ == column_of(l.of, l.reads[d][i]));
    }
    assert forall|d: int, i: int| 0 <= d < l.reads.len() && 0 <= i < l.reads[d].len() implies is_told(
        #[trigger] l.reads[d][i],
    ) by {
        let r = l.reads[d][i];
        assert(reads_well(l, d, r));
        assert(level_as(depths[d], l.of, l.reads[d], l.lists[d]));
        lemma_own_has(depths[d].0@);
        let own = own_of(depths[d].0@);
        assert(own[i].0@ == column_of(l.of, r));
        assert(depths[d].0@.contains(own[i]));
        let k = choose|k: int| 0 <= k < depths[d].0@.len() && depths[d].0@[k] == own[i];
        let name = depths[d].0@[k].0@;
        assert(is_column_of(depths, of, read, d, name));
        if exists|steps: Seq<Step>| #[trigger]
            read.contains(steps) && name == column_of(of, Reading { under: steps, list: false }) {
            let steps = choose|steps: Seq<Step>| #[trigger]
                read.contains(steps) && name == column_of(
                    of,
                    Reading { under: steps, list: false },
                );
            lemma_step_told(read, parts, input.var@, steps);
            let path = choose|path: Path| #[trigger]
                path_plain(path) && !is_own(path) && steps_of(path) == steps;
            assert(readable(of, Reading { under: steps, list: false }));
            lemma_column_unique(of, r, Reading { under: steps, list: false });
            assert(steps_of(path).take(steps.len() as int) =~= steps);
        } else {
            let j = choose|j: int|
                0 <= j < depths[d].1@.len() && (#[trigger] depths[d].1@[j]).0@ == name;
            let list = l.lists[d][j];
            assert(opens_well(l, d, list));
            assert(depths[d].1@[j].0@ == column_of(of, whole_of(list)));
            lemma_column_unique(of, r, whole_of(list));
            assert(opens_at(depths, d, list));
            assert(read_through(of, read, list));
            let (n, k) = choose|n: int, k: int| goes_through(of, read, list, n, k);
            assert(read.contains(read[n]));
            lemma_step_told(read, parts, input.var@, read[n]);
            let path = choose|path: Path| #[trigger]
                path_plain(path) && !is_own(path) && steps_of(path) == read[n];
            assert(r.under == steps_of(path).take(k + 1));
        }
    }
}

/// Where nothing is unnested before a step, no repeated field stands before it.
proof fn lemma_none_before(of: Typing, steps: Seq<Step>, n: int)
    requires
        0 <= n <= steps.len(),
        depth_of(of, steps, n) == 0,
    ensures
        forall|k: int| 0 <= k < n ==> !#[trigger] repeated_at(of, steps, k),
        last_open(of, steps, n) == 0,
    decreases n,
{
    if n > 0 {
        lemma_none_before(of, steps, n - 1);
    }
}

/// The value of a repeated field in its own event is of the shape that its column has.
proof fn lemma_whole_shaped(e: Record, r: Reading)
    requires
        r.list,
        r.under.len() > 0,
        depth_of(start(Root::Udm), r.under, r.under.len() - 1) == 0,
        repeated_at(start(Root::Udm), r.under, r.under.len() - 1),
        shaped_in(start(Root::Udm), Value::Map(e), r),
        names_only(r.under),
        reader_steps(r.under),
    ensures
        shaped(seen_as(From::Events, e, Map::empty()), Root::Udm, r.under),
{
    let of = start(Root::Udm);
    let v = Value::Map(e);
    let n = r.under.len() as int;
    let c = Map::<Seq<Text>, nat>::empty();
    lemma_none_before(of, r.under, n - 1);
    super::unnested::lemma_text_there(r.under);
    assert(r.under.subrange(0, n) =~= r.under);
    assert(behind(c, of, v, r.under, 0) == v);
    assert(raw(c, of, v, r.under) == column(v, spelled(r.under)));
    assert(items(c, of, v, r.under) == elements(column(v, spelled(r.under))));
}

/// The steps of a path that the lowering reads of an input of events, and what its column is called.
proof fn lemma_steps_named(l: Lowering, i: int, path: Path, all: bool)
    requires
        0 <= i < l.inputs@.len(),
        l.inputs@[i].source is Events,
        plain(l, path),
        located(l, path) matches Some((n, _)) && n == i,
        path.steps@.len() > 0,
    ensures
        ({
            let steps = (located(l, path)->0).1;
            let under = rootless(steps_of(path));
            &&& reader_steps(under)
            &&& written_as(steps) == spelled(under)
            &&& under.len() > 0 && names_only(under) ==> ends_repeated(steps) == repeated_at(
                start(Root::Udm),
                under,
                under.len() - 1,
            )
            &&& read_name(steps, all) == if ends_repeated(steps) && !all {
                element_of(under)
            } else {
                spelled(under)
            }
        }),
{
    let input = l.inputs@[i];
    let root = Root::Udm;
    let steps = (located(l, path)->0).1;
    let under = rootless(steps_of(path));
    let raw_steps = below_root(path.steps@);
    let n = raw_steps.len() as int;
    assert(input_of(l, path.of@) == Some(i));
    assert(path.steps@.map_values(|step: Raw| step_of(step)) =~= steps_of(path));
    assert(raw_steps.map_values(|step: Raw| step_of(step)) =~= under);
    assert(source_root(input.source, path.steps@) == root);
    assert(walked(root, raw_steps).steps == steps);
    lemma_first_steps(root, raw_steps, n);
    assert(steps.take(n) =~= steps);
    assert(under.take(n) =~= under);
    lemma_reader_below(path);
    if n > 0 && names_only(under) {
        lemma_walked_repeats(root, raw_steps, n - 1);
        assert(steps.last() == steps[n - 1]);
    }
}

/// The column of a layout that a path is read from: it was set for the same steps.
#[verifier::spinoff_prover]
proof fn lemma_path_column(
    l: Lowering,
    i: int,
    parts: Seq<Part>,
    path: Path,
    all: bool,
) -> (r: (int, int))
    requires
        0 <= i < l.inputs@.len(),
        l.inputs@[i].source is Events,
        is_laid(l.inputs@[i], parts),
        forall|k: int| 0 <= k < parts.len() ==> part_plain(#[trigger] parts[k]),
        plain(l, path),
        located(l, path) matches Some((n, steps)) && n == i && own_name(written_as(steps)) is None
            && l.inputs@[i].sets(read_name(steps, all)),
    ensures
        ({
            let lay = layout_of(l.inputs@[i]);
            let (steps, under) = ((located(l, path)->0).1, rootless(steps_of(path)));
            let one = lay.reads[r.0][r.1];
            &&& 0 <= r.0 < lay.reads.len() && 0 <= r.1 < lay.reads[r.0].len()
            &&& lay.of == start(Root::Udm)
            &&& one.under == under
            &&& readable(start(Root::Udm), one)
            &&& read_name(steps, all) == column_of(start(Root::Udm), one)
            &&& !of_a_time(Root::Udm, under)
            &&& own_under(From::Events, Root::Udm, under) is None
            &&& one.list ==> all && ends_repeated(steps) && r.0 == 0 && depth_of(
                start(Root::Udm),
                under,
                under.len() - 1,
            ) == 0
            &&& !one.list ==> !(all && ends_repeated(steps))
            &&& repeated_at(start(Root::Udm), under, under.len() - 1) == ends_repeated(steps)
        }),
{
    hide(is_laid);
    hide(plain);
    let input = l.inputs@[i];
    let lay = layout_of(input);
    let of = start(Root::Udm);
    lemma_layout_told(input, parts);
    let steps = (located(l, path)->0).1;
    let name = read_name(steps, all);
    let under = rootless(steps_of(path));
    assert(is_set_in(lay, name));
    let (d, j) = choose|d: int, j: int|
        0 <= d < lay.reads.len() && 0 <= j < lay.reads[d].len() && column_of(
            lay.of,
            #[trigger] lay.reads[d][j],
        ) == name;
    let r = lay.reads[d][j];
    assert(reads_well(lay, d, r));
    assert(is_told(r));
    lemma_steps_named(l, i, path, all);
    lemma_named_under(r, under, ends_repeated(steps) && !all);
    let (told, k) = choose|told: Path, k: int| #[trigger]
        path_plain(told) && !is_own(told) && 0 < k <= steps_of(told).len() && r.under
            == #[trigger] steps_of(told).take(k) && (!r.list ==> k == steps_of(told).len());
    assert(!of_a_time(Root::Udm, under));
    lemma_no_own_name(under);
    assert(names_only(under) && under.len() > 0);
    assert(repeated_at(of, under, under.len() - 1) == ends_repeated(steps));
    if r.list {
        assert(level_of(of, r) == d);
    }
    (d, j)
}

/// A path that an input has a column for has there what the meaning reads of the copy.
#[verifier::spinoff_prover]
proof fn lemma_path_there(
    l: Lowering,
    i: int,
    parts: Seq<Part>,
    path: Path,
    all: bool,
    q: Asked,
    asked: Asked,
    w: World,
    at: Scope,
    e: Tuple,
    c: Copy,
    t: Tuple,
)
    requires
        0 <= i < l.inputs@.len() && i <= usize::MAX,
        l.inputs@[i].source is Events,
        is_laid(l.inputs@[i], parts),
        forall|k: int| 0 <= k < parts.len() ==> part_plain(#[trigger] parts[k]),
        plain(l, path),
        located(l, path) matches Some((n, steps)) && n == i && own_name(written_as(steps)) is None
            && l.inputs@[i].sets(read_name(steps, all)) && one(
            column(Value::Map(at.row), read_name(steps, all)),
        ) == one(column(Value::Map(t.row), read_name(steps, all))),
        seen(q, path.of@) == seen_as(From::Events, e.row, c),
        q.env == asked.env,
        row_of_copy(asked, layout_of(l.inputs@[i]), Root::Udm, From::Events, e, c, t),
        event_shaped(layout_of(l.inputs@[i]), e.row),
    ensures
        path_fits(l, Ctx::Below(i as usize), q, w, at, path, all),
{
    hide(is_laid);
    hide(layout_of);
    let root = Root::Udm;
    let of = start(root);
    let lay = layout_of(l.inputs@[i]);
    let (d, j) = lemma_path_column(l, i, parts, path, all);
    let r = lay.reads[d][j];
    let under = rootless(steps_of(path));
    let steps = (located(l, path)->0).1;
    let seen_here = seen(q, path.of@);
    if r.list {
        assert(shaped_in(lay.of, Value::Map(e.row), r));
        lemma_whole_shaped(e.row, r);
        lemma_none_before(of, under, under.len() - 1);
        assert(shaped(seen_here, root, under));
        assert(told_of(seen_here, root, under, true));
        lemma_list_told(q, seen_here, root, under, true);
        assert(level_of(of, r) == 0);
        lemma_own_fits(l, q, w, at, i, path, all);
    } else {
        assert(read_at(asked, seen_here, root, under) == read_at(q, seen_here, root, under));
        assert(r == (Reading { under, list: false }));
        lemma_copy_fits(l, q, w, at, i, path);
        assert(path_fits(l, Ctx::Below(i as usize), q, w, at, path, false));
    }
}

/// The steps of a reader's path behind the source's name are the reader's too.
proof fn lemma_reader_below(path: Path)
    requires
        reader_path(path),
    ensures
        reader_steps(rootless(steps_of(path))),
{
    let steps = steps_of(path);
    if prefix(steps) is Some {
        assert forall|i: int| 0 <= i < steps.skip(1).len() implies (#[trigger] steps.skip(
            1,
        )[i] matches Step::Name(name) ==> super::spelled::unique::reader_name(name)) by {
            assert(steps.skip(1)[i] == steps[i + 1]);
        }
    }
}

/// A column of a layout that is named by the text of some steps, or as their element, is of those.
proof fn lemma_named_under(r: Reading, under: Seq<Step>, element: bool)
    requires
        readable(start(Root::Udm), r),
        reader_steps(under),
        column_of(start(Root::Udm), r) == if element {
            element_of(under)
        } else {
            spelled(under)
        },
    ensures
        r.under == under,
        r.list ==> !element && level_of(start(Root::Udm), r) == 0,
        !r.list ==> element == repeated_at(start(Root::Udm), under, under.len() - 1),
{
    reveal_strlit("$element.");
    reveal_strlit("$list.");
    let of = start(Root::Udm);
    let x = column_of(of, r);
    lemma_spelled_not_dollar(under);
    lemma_spelled_not_dollar(r.under);
    super::spelled::unique::lemma_spelled_body(r.under);
    assert(x.len() > 0) by {
        super::unnested::lemma_text_there(r.under);
    }
    if element {
        assert(x[0] == '$' && x[1] == 'e');
        assert(x.skip(9) =~= spelled(under));
        assert(x.skip(9) =~= spelled(r.under));
    }
    lemma_spelled_unique(r.under, under);
}

/// Steps whose text is none of the source's own names are no such column.
proof fn lemma_no_own_name(under: Seq<Step>)
    requires
        own_name(spelled(under)) is None,
    ensures
        own_under(From::Events, Root::Udm, under) is None,
{
    reveal_strlit("metadata");
    reveal_strlit("id");
    reveal_strlit("event_timestamp");
    reveal_strlit("metadata.id");
    reveal_strlit("metadata.event_timestamp");
    reveal_with_fuel(spelled, 3);
    if own_under(From::Events, Root::Udm, under) is Some {
        assert(under.drop_last().drop_last() =~= Seq::<Step>::empty());
        assert(under.drop_last() =~= seq![under[0]]);
        assert(spelled(under) =~= "metadata.id"@ || spelled(under)
            =~= "metadata.event_timestamp"@);
    }
}

// ---- The placeholders' columns beside them

/// Whether a name is that of a placeholder's column, or the part of one before its dot.
pub(super) open spec fn of_held(name: Text) -> bool {
    "$ph"@.is_prefix_of(name)
}

/// Whether a name is one that the reader gives a placeholder: without a dot and without a `[`.
pub(super) open spec fn is_single(name: Text) -> bool {
    forall|k: int| 0 <= k < name.len() ==> #[trigger] name[k] != '.' && name[k] != '['
}

/// What is asked of an event of the run: it has no column of a name that the lowering gives a
/// placeholder's, and its id and its time are no list of one.
pub(super) open spec fn event_plain(e: Record) -> bool {
    &&& forall|name: Text| #[trigger] holds(e, name) ==> !of_held(name)
    &&& one(column(Value::Map(e), "$id"@)) == column(Value::Map(e), "$id"@)
    &&& one(column(Value::Map(e), "$time"@)) == column(Value::Map(e), "$time"@)
}

/// Whether two rows have the same under every name that is no placeholder's.
spec fn held_apart(a: Record, b: Record) -> bool {
    forall|n: Text| #[trigger]
        of_held(n) || holds(a, n) == holds(b, n) && value_at(a, n) == value_at(b, n)
}

/// Then they have the same below each such name.
proof fn lemma_held_below(a: Record, b: Record, name: Text, most: nat)
    requires
        held_apart(a, b),
        !of_held(name),
    ensures
        below(Value::Map(a), name, most) == below(Value::Map(b), name, most),
    decreases most,
{
    if 1 < most <= name.len() {
        let at = most - 1;
        let stem = name.take(at);
        assert(!of_held(stem)) by {
            if of_held(stem) {
                assert(name.subrange(0, "$ph"@.len() as int) =~= "$ph"@);
            }
        }
        lemma_found(a, stem);
        lemma_found(b, stem);
        assert(holds(a, stem) == holds(b, stem) && value_at(a, stem) == value_at(b, stem));
        lemma_held_below(a, b, name, at as nat);
    }
}

/// And each such name reads the same of both.
proof fn lemma_held_reads(a: Record, b: Record, name: Text)
    requires
        held_apart(a, b),
        !of_held(name),
    ensures
        column(Value::Map(a), name) == column(Value::Map(b), name),
{
    reveal(column);
    assert(holds(a, name) == holds(b, name) && value_at(a, name) == value_at(b, name));
    lemma_held_below(a, b, name, name.len());
}

/// The placeholders' columns set over a row leave the others.
proof fn lemma_held_over(row: Record, set: Record)
    requires
        forall|i: int| 0 <= i < set.len() ==> of_held((#[trigger] set[i]).0),
    ensures
        held_apart(over(row, set), row),
    decreases set.len(),
{
    if set.len() > 0 {
        let (rest, last) = (set.drop_last(), set.last());
        assert forall|i: int| 0 <= i < rest.len() implies of_held((#[trigger] rest[i]).0) by {
            assert(rest[i] == set[i]);
        }
        lemma_held_over(row, rest);
        assert(of_held(set[set.len() - 1].0));
        assert forall|n: Text| #[trigger]
            of_held(n) || holds(over(row, set), n) == holds(row, n) && value_at(over(row, set), n)
                == value_at(row, n) by {
            lemma_with(over(row, rest), last.0, last.1, n);
            assert(of_held(n) || holds(over(row, rest), n) == holds(row, n));
        }
    }
}

/// Nothing stands below the name of a placeholder's column that a row has none of.
proof fn lemma_none_under(row: Record, x: Text, most: nat)
    requires
        !holds(row, "$ph"@),
        is_single(x),
        most <= "$ph."@.len() + x.len(),
    ensures
        below(Value::Map(row), "$ph."@ + x, most) is Missing,
    decreases most,
{
    reveal_strlit("$ph.");
    reveal_strlit("$ph");
    let name = "$ph."@ + x;
    if 1 < most <= name.len() {
        let at = most - 1;
        if name[at] == '.' {
            if at > 3 {
                assert(name[at] == x[at - 4]);
            }
            assert(at == 3);
            assert(name.take(3) =~= "$ph"@);
        }
        lemma_none_under(row, x, at as nat);
    }
}

/// The columns of some placeholders over a row have what each was given last, and the row no
/// other.
proof fn lemma_held_set(
    ctx: Pages,
    v: Text,
    b: Bound,
    cols: Seq<int>,
    n: int,
    row: Record,
    set: Record,
    x: Text,
)
    requires
        0 <= n <= set.len(),
        set.len() == cols.len(),
        forall|k: int|
            0 <= k < set.len() ==> (#[trigger] set[k]) == (
                "$ph."@ + defined(line_at(ctx.query, cols[k]))->Some_0.0,
                own_value(ctx, v, b, cols[k]),
            ),
        !holds(row, "$ph."@ + x),
    ensures
        ({
            let (all, held) = (over(row, set.take(n)), own_held(ctx, v, b, cols, n).values);
            &&& holds(all, "$ph."@ + x) == held.contains_key(x)
            &&& held.contains_key(x) ==> value_at(all, "$ph."@ + x) == held[x]
        }),
    decreases n,
{
    if n > 0 {
        lemma_held_set(ctx, v, b, cols, n - 1, row, set, x);
        let (now, less) = (set.take(n), set.take(n - 1));
        assert(now.drop_last() =~= less);
        assert(now.last() == set[n - 1]);
        lemma_with(over(row, less), now.last().0, now.last().1, "$ph."@ + x);
        let y = defined(line_at(ctx.query, cols[n - 1]))->Some_0.0;
        if "$ph."@ + y == "$ph."@ + x {
            lemma_same_end("$ph."@, y, x);
        }
    } else {
        assert(set.take(0) =~= Seq::empty());
    }
}

/// A row of a copy has no column of a placeholder, as its event has none.
#[verifier::spinoff_prover]
proof fn lemma_none_held(
    asked: Asked,
    lay: Layout,
    root: Root,
    from: From,
    e: Tuple,
    c: Copy,
    t: Tuple,
    name: Text,
)
    requires
        row_of_copy(asked, lay, root, from, e, c, t),
        laid(lay),
        event_plain(e.row),
        of_held(name),
        !beside(name),
    ensures
        !holds(t.row, name),
{
    reveal_strlit("$ph");
    reveal_strlit("$list.");
    reveal_strlit("$element.");
    assert(!holds(e.row, name));
    assert("$ph"@[1] == 'p' && name[0] == '$' && name[1] == 'p') by {
        assert(name.subrange(0, 3) =~= "$ph"@);
        assert(name.subrange(0, 3)[0] == name[0] && name.subrange(0, 3)[1] == name[1]);
    }
    let (ns, k) = (lay.reads.len() as int, many(lay, lay.reads.len() as int));
    if made(lay, name, ns, k) {
        if exists|d: int, i: int|
            0 <= d < ns && 0 <= i < lay.reads[d].len() && column_of(
                lay.of,
                #[trigger] lay.reads[d][i],
            ) == name {
            let (d, i) = choose|d: int, i: int|
                0 <= d < ns && 0 <= i < lay.reads[d].len() && column_of(
                    lay.of,
                    #[trigger] lay.reads[d][i],
                ) == name;
            let r = lay.reads[d][i];
            assert(reads_well(lay, d, r));
            lemma_spelled_not_dollar(r.under);
            assert(column_of(lay.of, r)[1] == 'p');
        } else {
            let (d, i) = choose|d: int, i: int|
                is_open(lay, ns, k, d, i) && element_of(#[trigger] lay.lists[d][i]) == name;
            assert(element_of(lay.lists[d][i])[1] == 'e');
        }
        assert(false);
    }
}

/// What a run and a lowering have for a query, beside the rows: the answers, the time and the text
/// that the pages ask with, nothing too large, and each input from where the meaning reads its
/// variable.
pub(super) open spec fn run_fits(l: Lowering, ctx: Pages, w: World) -> bool {
    &&& ctx.base.env == w.env
    &&& ctx.base.own == w.module.tokenizers
    &&& ctx.base.now == w.run.now
    &&& !ctx.base.search
    &&& !l.search
    &&& !l.rows
    &&& ctx.base.query == l.session.source()
    &&& l.session.large().len() == 0
    &&& admits(w.module, w.env)
    &&& answers_boxes(ctx.base, w)
    &&& l.profile.says().language == "yaral"@
    &&& forall|i: int|
        0 <= i < l.inputs@.len() ==> comes_from(
            (#[trigger] l.inputs@[i]).source,
            source_of(ctx, l.inputs@[i].var@),
        ) && variables(ctx.query).contains(l.inputs@[i].var@)
    &&& forall|name: Text| #[trigger] l.placeholders.at(name) is Some ==> is_single(name)
}

/// What the lines about an input are asked of an event of it: the event alone, and each
/// variable's rows from where the meaning says.
proof fn lemma_own_seen(
    l: Lowering,
    ctx: Pages,
    w: World,
    v: Text,
    b: Bound,
    cols: Seq<int>,
    n: int,
)
    requires
        run_fits(l, ctx, w),
        variables(ctx.query).contains(v),
        b.row < rows_of(ctx, v).len(),
    ensures
        seen(own_ask(ctx, v, b, cols, n), v) == (super::meaning::asked::Seen {
            from: source_of(ctx, v),
            event: rows_of(ctx, v)[b.row as int].record,
            there: true,
            copy: b.copy,
        }),
        forall|i: int|
            0 <= i < l.inputs@.len() ==> comes_from(
                (#[trigger] l.inputs@[i]).source,
                seen(own_ask(ctx, v, b, cols, n), l.inputs@[i].var@).from,
            ),
{
    let p = only(v, b);
    let vars = variables(ctx.query);
    lemma_event_of(ctx, vars, p, v);
    assert forall|i: int| 0 <= i < l.inputs@.len() implies comes_from(
        (#[trigger] l.inputs@[i]).source,
        seen(own_ask(ctx, v, b, cols, n), l.inputs@[i].var@).from,
    ) by {
        lemma_event_of(ctx, vars, p, l.inputs@[i].var@);
    }
}

/// The columns that an input gives its placeholders, as a record of each event.
proof fn lemma_bound_set(m: Made, ctx: Pages, i: int, f: Fed, b: Bound)
    requires
        made_right(m, ctx.query),
        plain_lines(ctx.query),
        0 <= i < m.was.inputs@.len(),
        fed_of(m, ctx, i, f),
    ensures
        ({
            let set = pairs_with(f.reads.bound, (f.reads.values)(b));
            let (cols, v) = (cols_of(m, i), var_of(m, i));
            &&& set.len() == cols.len()
            &&& forall|k: int|
                0 <= k < set.len() ==> (#[trigger] set[k]) == (
                    "$ph."@ + defined(line_at(ctx.query, cols[k]))->Some_0.0,
                    own_value(ctx, v, b, cols[k]),
                )
            &&& forall|k: int| 0 <= k < set.len() ==> of_held((#[trigger] set[k]).0)
        }),
{
    hide(made_right);
    hide(defined);
    let set = pairs_with(f.reads.bound, (f.reads.values)(b));
    let cols = cols_of(m, i);
    assert(f.reads.bound.len() == cols.len()) by {
        reveal(made_right);
        super::ordinary::lemma_same_sizes(m);
        assert(m.none.bound@[i]@.len() == 0);
    }
    assert forall|k: int| 0 <= k < set.len() implies (#[trigger] set[k]) == (
        "$ph."@ + defined(line_at(ctx.query, cols[k]))->Some_0.0,
        own_value(ctx, var_of(m, i), b, cols[k]),
    ) && of_held(set[k].0) by {
        lemma_col_named(m, ctx, i, f, k);
        reveal_strlit("$ph.");
        reveal_strlit("$ph");
        assert(set[k].0.subrange(0, 3) =~= "$ph"@);
    }
}

/// The row of an event, with the first of its placeholders, has each variable's value.
#[verifier::spinoff_prover]
proof fn lemma_variables_fit(
    l: Lowering,
    m: Made,
    ctx: Pages,
    i: int,
    f: Fed,
    t: Tuple,
    b: Bound,
    n: int,
)
    requires
        made_right(m, ctx.query),
        plain_lines(ctx.query),
        0 <= i < m.was.inputs@.len(),
        i <= usize::MAX,
        fed_of(m, ctx, i, f),
        run_fits(l, ctx, f.reads.world),
        0 <= n <= f.reads.bound.len(),
        forall|name: Text| #[trigger] of_held(name) && !beside(name) ==> !holds(t.row, name),
        forall|k: int|
            0 <= k < cols_of(m, i).len() ==> one(
                #[trigger] own_value(ctx, var_of(m, i), b, cols_of(m, i)[k]),
            ) == own_value(ctx, var_of(m, i), b, cols_of(m, i)[k]),
    ensures
        fits_variables(
            l,
            Ctx::Below(i as usize),
            own_ask(ctx, var_of(m, i), b, cols_of(m, i), n),
            f.reads.world,
            row_at(f.reads, t, b, n),
        ),
{
    hide(made_right);
    hide(fed_of);
    hide(defined);
    let (cols, v, r) = (cols_of(m, i), var_of(m, i), f.reads);
    let q = own_ask(ctx, v, b, cols, n);
    let here = Ctx::Below(i as usize);
    let set = pairs_with(r.bound, (r.values)(b));
    let at = row_at(r, t, b, n);
    lemma_bound_set(m, ctx, i, f, b);
    assert forall|name: Text| #[trigger] placeholder_column(l, name, here) implies gives(
        r.world,
        read_term(l, placeholder_input(l.placeholders.at(name)->0, here), "$ph."@ + name, here),
        at,
        held(q, name),
    ) by {
        reveal_strlit("$ph.");
        reveal_strlit("$ph");
        let full = "$ph."@ + name;
        assert(full.subrange(0, 3) =~= "$ph"@);
        assert(!beside(full) && !beside("$ph"@)) by {
            assert forall|k: int| 0 <= k < full.len() implies full[k] != '[' by {
                if k >= 4 {
                    assert(full[k] == name[k - 4]);
                }
            }
        }
        assert(of_held(full) && of_held("$ph"@));
        lemma_held_set(ctx, v, b, cols, n, t.row, set, name);
        assert(column(Value::Map(at.row), full) == held(q, name)) by {
            reveal(column);
            if !q.held.contains_key(name) {
                lemma_bare_start(t.row, set.take(n));
                lemma_none_under(at.row, name, full.len());
            }
        }
        if q.held.contains_key(name) {
            assert forall|k: int| 0 <= k < cols.len() implies defined(
                line_at(ctx.query, #[trigger] cols[k]),
            ) is Some by {
                lemma_col_named(m, ctx, i, f, k);
            }
            lemma_own_held(ctx, v, b, cols, n);
        }
        lemma_plain_gives(r.world, means::Term::Field(full, None), at, held(q, name));
    }
}

/// No placeholder's column is called as the part before the dot of each.
proof fn lemma_bare_start(row: Record, set: Record)
    requires
        !holds(row, "$ph"@),
        forall|k: int| 0 <= k < set.len() ==> "$ph."@.is_prefix_of((#[trigger] set[k]).0),
    ensures
        !holds(over(row, set), "$ph"@),
    decreases set.len(),
{
    if set.len() > 0 {
        let (rest, last) = (set.drop_last(), set.last());
        assert forall|k: int| 0 <= k < rest.len() implies "$ph."@.is_prefix_of(
            (#[trigger] rest[k]).0,
        ) by {
            assert(rest[k] == set[k]);
        }
        lemma_bare_start(row, rest);
        lemma_with(over(row, rest), last.0, last.1, "$ph"@);
        assert("$ph."@.is_prefix_of(set[set.len() - 1].0));
        reveal_strlit("$ph.");
        reveal_strlit("$ph");
    }
}

/// What is asked of the events that an input is read from: none has a column of a name that the
/// lowering gives one of its own, and the field of a placeholder holds no list of one.
pub(super) open spec fn events_plain(m: Made, ctx: Pages, i: int, r: Reads) -> bool {
    &&& forall|k: int| 0 <= k < r.events.len() ==> event_plain((#[trigger] r.events[k]).row)
    &&& forall|t: Tuple, b: Bound, k: int|
        #![trigger bare_row(r, t, b), own_value(ctx, var_of(m, i), b, cols_of(m, i)[k])]
        bare_row(r, t, b) && 0 <= k < cols_of(m, i).len() ==> one(
            own_value(ctx, var_of(m, i), b, cols_of(m, i)[k]),
        ) == own_value(ctx, var_of(m, i), b, cols_of(m, i)[k])
}

/// The row of an event, with the first of its placeholders, under the name of a field.
#[verifier::spinoff_prover]
proof fn lemma_field_fit(
    l: Lowering,
    i: int,
    parts: Seq<Part>,
    path: Path,
    all: bool,
    q: Asked,
    r: Reads,
    at: Scope,
    e: Tuple,
    c: Copy,
    t: Tuple,
)
    requires
        0 <= i < l.inputs@.len(),
        i <= usize::MAX,
        l.inputs@[i] == r.input,
        l.inputs@[i].source is Events,
        is_laid(l.inputs@[i], parts),
        forall|k: int| 0 <= k < parts.len() ==> part_plain(#[trigger] parts[k]),
        plain(l, path),
        located(l, path) matches Some((a, steps)) && a == i && own_name(written_as(steps)) is None
            && l.inputs@[i].sets(read_name(steps, all)),
        seen(q, l.inputs@[i].var@) == seen_as(From::Events, e.row, c),
        q.env == r.q.env,
        held_apart(at.row, t.row),
        row_of_copy(r.q, layout_of(r.input), Root::Udm, From::Events, e, c, t),
        event_shaped(layout_of(r.input), e.row),
    ensures
        path_fits(l, Ctx::Below(i as usize), q, r.world, at, path, all),
{
    hide(is_laid);
    hide(path_fits);
    hide(plain);
    hide(event_shaped);
    hide(row_of_copy);
    hide(layout_of);
    let lay = layout_of(r.input);
    let name = read_name((located(l, path)->0).1, all);
    lemma_layout_told(r.input, parts);
    lemma_input_named(l, path.of@);
    assert(is_set_in(lay, name));
    let (d, j) = choose|d: int, j: int|
        0 <= d < lay.reads.len() && 0 <= j < lay.reads[d].len() && column_of(
            lay.of,
            #[trigger] lay.reads[d][j],
        ) == name;
    lemma_not_held(lay, d, j);
    lemma_held_reads(at.row, t.row, name);
    lemma_path_there(l, i, parts, path, all, q, r.q, r.world, at, e, c, t);
}

/// The row of an event, with the first of its placeholders, under the names that the event has
/// itself and those of its fields.
#[verifier::spinoff_prover]
proof fn lemma_fields_fit(
    l: Lowering,
    m: Made,
    ctx: Pages,
    i: int,
    f: Fed,
    parts: Seq<Part>,
    t: Tuple,
    b: Bound,
    n: int,
)
    requires
        made_right(m, ctx.query),
        plain_lines(ctx.query),
        0 <= i < m.was.inputs@.len(),
        0 <= i < l.inputs@.len(),
        i <= usize::MAX,
        fed_of(m, ctx, i, f),
        l.inputs@[i] == f.reads.input,
        l.inputs@[i].var@ == var_of(m, i),
        l.inputs@[i].source is Events,
        is_laid(l.inputs@[i], parts),
        forall|k: int| 0 <= k < parts.len() ==> part_plain(#[trigger] parts[k]),
        run_fits(l, ctx, f.reads.world),
        f.reads.q.env == ctx.base.env,
        source_told(ctx, any_row(), var_of(m, i), f.reads),
        bare_row(f.reads, t, b),
        event_plain(f.reads.events[b.row as int].row),
        0 <= n <= f.reads.bound.len(),
    ensures
        ({
            let (q, w) = (own_ask(ctx, var_of(m, i), b, cols_of(m, i), n), f.reads.world);
            let (at, here) = (row_at(f.reads, t, b, n), Ctx::Below(i as usize));
            &&& forall|path: Path, all: bool|
                plain(l, path) && (located(l, path) matches Some((a, steps)) && a == i && own_name(
                    written_as(steps),
                ) is None && l.inputs@[i].sets(read_name(steps, all))) ==> #[trigger] path_fits(
                    l,
                    here,
                    q,
                    w,
                    at,
                    path,
                    all,
                )
            &&& forall|name: Text|
                name == "$id"@ || name == "$time"@ ==> gives(
                    w,
                    #[trigger] read_term(l, i, name, here),
                    at,
                    looked(record(seen(q, var_of(m, i))), name),
                )
        }),
{
    hide(made_right);
    hide(fed_of);
    hide(is_laid);
    hide(path_fits);
    hide(plain);
    hide(event_shaped);
    hide(held_apart);
    hide(run_fits);
    hide(own_ask);
    hide(row_of_copy);
    hide(layout_of);
    hide(located);
    let (cols, v, r) = (cols_of(m, i), var_of(m, i), f.reads);
    let (q, w) = (own_ask(ctx, v, b, cols, n), r.world);
    let (at, here) = (row_at(r, t, b, n), Ctx::Below(i as usize));
    let e = r.events[b.row as int];
    let lay = layout_of(r.input);
    let set = pairs_with(r.bound, (r.values)(b));
    lemma_bound_set(m, ctx, i, f, b);
    lemma_held_over(t.row, set.take(n));
    assert(q.env == r.q.env && variables(ctx.query).contains(v)) by {
        reveal(run_fits);
        reveal(own_ask);
    }
    lemma_own_seen(l, ctx, w, v, b, cols, n);
    lemma_layout_told(r.input, parts);
    assert(rows_of(ctx, v)[b.row as int].record == e.row);
    assert(source_of(ctx, v) is Events) by {
        reveal(run_fits);
    }
    assert(own_root(r.input.source) == Root::Udm && r.came == From::Events);
    assert(seen(q, v) == seen_as(From::Events, e.row, b.copy));
    assert forall|path: Path, all: bool|
        plain(l, path) && (located(l, path) matches Some((a, steps)) && a == i && own_name(
            written_as(steps),
        ) is None && l.inputs@[i].sets(read_name(steps, all))) implies #[trigger] path_fits(
        l,
        here,
        q,
        w,
        at,
        path,
        all,
    ) by {
        lemma_field_fit(l, i, parts, path, all, q, r, at, e, b.copy, t);
    }
    assert forall|name: Text| name == "$id"@ || name == "$time"@ implies gives(
        w,
        #[trigger] read_term(l, i, name, here),
        at,
        looked(record(seen(q, v)), name),
    ) by {
        lemma_own_kept(r.q, lay, own_root(r.input.source), r.came, e, b.copy, t, name);
        lemma_held_reads(at.row, t.row, name);
        reveal_strlit("$id");
        reveal_strlit("$time");
        assert(record(seen(q, v)) == Value::Map(e.row));
        lemma_plain_gives(
            w,
            means::Term::Field(name, None),
            at,
            looked(record(seen(q, v)), name),
        );
    }
}

/// No column of a layout is called as a placeholder's.
proof fn lemma_not_held(lay: Layout, d: int, j: int)
    requires
        laid(lay),
        0 <= d < lay.reads.len(),
        0 <= j < lay.reads[d].len(),
    ensures
        !of_held(column_of(lay.of, lay.reads[d][j])),
{
    let r = lay.reads[d][j];
    let name = column_of(lay.of, r);
    assert(reads_well(lay, d, r));
    lemma_spelled_not_dollar(r.under);
    reveal_strlit("$ph");
    reveal_strlit("$list.");
    reveal_strlit("$element.");
    if of_held(name) {
        assert(name.subrange(0, 3) =~= "$ph"@);
        assert(name.subrange(0, 3)[0] == name[0] && name.subrange(0, 3)[1] == name[1]);
        assert(false);
    }
}

/// The id and the time of an event stay as the event has them, in the row of each of its copies.
#[verifier::spinoff_prover]
proof fn lemma_own_kept(
    asked: Asked,
    lay: Layout,
    root: Root,
    from: From,
    e: Tuple,
    c: Copy,
    t: Tuple,
    name: Text,
)
    requires
        row_of_copy(asked, lay, root, from, e, c, t),
        laid(lay),
        name == "$id"@ || name == "$time"@,
    ensures
        column(Value::Map(t.row), name) == column(Value::Map(e.row), name),
        !of_held(name),
{
    reveal_strlit("$ph");
    reveal_strlit("$id");
    reveal_strlit("$time");
    reveal_strlit("$list.");
    reveal_strlit("$element.");
    let (ns, k) = (lay.reads.len() as int, many(lay, lay.reads.len() as int));
    if of_held(name) {
        assert(name.subrange(0, 3)[1] == name[1]);
    }
    assert(!beside(name));
    if made(lay, name, ns, k) {
        if exists|d: int, i: int|
            0 <= d < ns && 0 <= i < lay.reads[d].len() && column_of(
                lay.of,
                #[trigger] lay.reads[d][i],
            ) == name {
            let (d, i) = choose|d: int, i: int|
                0 <= d < ns && 0 <= i < lay.reads[d].len() && column_of(
                    lay.of,
                    #[trigger] lay.reads[d][i],
                ) == name;
            let r = lay.reads[d][i];
            assert(reads_well(lay, d, r));
            lemma_spelled_not_dollar(r.under);
            assert(column_of(lay.of, r)[1] == name[1]);
        } else {
            let (d, i) = choose|d: int, i: int|
                is_open(lay, ns, k, d, i) && element_of(#[trigger] lay.lists[d][i]) == name;
            assert(element_of(lay.lists[d][i])[1] == 'e');
        }
        assert(false);
    }
    assert(holds(t.row, name) == holds(e.row, name) && value_at(t.row, name) == value_at(
        e.row,
        name,
    ));
    reveal(column);
    lemma_no_dot_below(t.row, name, name.len());
    lemma_no_dot_below(e.row, name, name.len());
}

/// Nothing stands below a name without a dot.
proof fn lemma_no_dot_below(row: Record, name: Text, most: nat)
    requires
        forall|k: int| 0 <= k < name.len() ==> #[trigger] name[k] != '.',
    ensures
        below(Value::Map(row), name, most) is Missing,
    decreases most,
{
    if 1 < most <= name.len() {
        lemma_no_dot_below(row, name, (most - 1) as nat);
    }
}

/// Each row of an input fits what is asked of its event.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_rows_fit(
    l: Lowering,
    m: Made,
    ctx: Pages,
    i: int,
    f: Fed,
    parts: Seq<Part>,
)
    requires
        made_right(m, ctx.query),
        plain_lines(ctx.query),
        0 <= i < m.was.inputs@.len(),
        0 <= i < l.inputs@.len(),
        i <= usize::MAX,
        fed_of(m, ctx, i, f),
        l.inputs@[i] == f.reads.input,
        l.inputs@[i].var@ == var_of(m, i),
        l.inputs@[i].source is Events,
        is_laid(l.inputs@[i], parts),
        forall|k: int| 0 <= k < parts.len() ==> part_plain(#[trigger] parts[k]),
        run_fits(l, ctx, f.reads.world),
        f.reads.q.env == ctx.base.env,
        source_told(ctx, any_row(), var_of(m, i), f.reads),
        events_plain(m, ctx, i, f.reads),
    ensures
        rows_fit(Made { l, ..m }, ctx, i, f.reads),
{
    hide(made_right);
    hide(fed_of);
    hide(is_laid);
    hide(path_fits);
    hide(plain);
    hide(fits_variables);
    hide(run_fits);
    hide(own_ask);
    hide(event_plain);
    let r = f.reads;
    let (v, cols, w, here) = (var_of(m, i), cols_of(m, i), r.world, Ctx::Below(i as usize));
    assert(Made { l, ..m }.was == m.was);
    assert forall|t: Tuple, b: Bound, n: int| #[trigger]
        bare_row(r, t, b) && 0 <= n <= r.bound.len() implies fits(
        l,
        here,
        own_ask(ctx, v, b, cols, n),
        w,
        #[trigger] row_at(r, t, b, n),
    ) by {
        let (q, at) = (own_ask(ctx, v, b, cols, n), row_at(r, t, b, n));
        let e = r.events[b.row as int];
        assert(event_plain(e.row));
        lemma_layout_told(r.input, parts);
        assert forall|name: Text| #[trigger] of_held(name) && !beside(name) implies !holds(
            t.row,
            name,
        ) by {
            lemma_none_held(
                r.q,
                layout_of(r.input),
                own_root(r.input.source),
                r.came,
                e,
                b.copy,
                t,
                name,
            );
        }
        lemma_variables_fit(l, m, ctx, i, f, t, b, n);
        lemma_fields_fit(l, m, ctx, i, f, parts, t, b, n);
        assert(rows_of(ctx, v).len() == r.events.len());
        assert(variables(ctx.query).contains(v)) by {
            reveal(run_fits);
        }
        lemma_own_seen(l, ctx, w, v, b, cols, n);
        lemma_one_fits(l, ctx, i, w, v, b, cols, n, at);
    }
}

/// Together that is all that a row of one input is asked.
#[verifier::spinoff_prover]
proof fn lemma_one_fits(
    l: Lowering,
    ctx: Pages,
    i: int,
    w: World,
    v: Text,
    b: Bound,
    cols: Seq<int>,
    n: int,
    at: Scope,
)
    requires
        run_fits(l, ctx, w),
        0 <= i < l.inputs@.len(),
        i <= usize::MAX,
        l.inputs@[i].var@ == v,
        l.inputs@[i].source is Events,
        fits_variables(l, Ctx::Below(i as usize), own_ask(ctx, v, b, cols, n), w, at),
        forall|a: int|
            0 <= a < l.inputs@.len() ==> comes_from(
                (#[trigger] l.inputs@[a]).source,
                seen(own_ask(ctx, v, b, cols, n), l.inputs@[a].var@).from,
            ),
        forall|path: Path, all: bool|
            plain(l, path) && (located(l, path) matches Some((a, steps)) && a == i && own_name(
                written_as(steps),
            ) is None && l.inputs@[i].sets(read_name(steps, all))) ==> #[trigger] path_fits(
                l,
                Ctx::Below(i as usize),
                own_ask(ctx, v, b, cols, n),
                w,
                at,
                path,
                all,
            ),
        forall|name: Text|
            name == "$id"@ || name == "$time"@ ==> gives(
                w,
                #[trigger] read_term(l, i, name, Ctx::Below(i as usize)),
                at,
                looked(record(seen(own_ask(ctx, v, b, cols, n), v)), name),
            ),
    ensures
        fits(l, Ctx::Below(i as usize), own_ask(ctx, v, b, cols, n), w, at),
{
    hide(fits_variables);
    hide(plain);
    let q = own_ask(ctx, v, b, cols, n);
    let here = Ctx::Below(i as usize);
    assert(answers_boxes(q, w));
    assert forall|table: Text| #[trigger] input_of(l, "%"@ + table) != Some(i) by {
        lemma_input_named(l, "%"@ + table);
        reveal_strlit("%");
        if input_of(l, "%"@ + table) == Some(i) {
            assert(v == "%"@ + table);
            assert(v[0] == '%');
            assert(source_of(ctx, v) is Table);
            assert(comes_from(l.inputs@[i].source, source_of(ctx, v)));
        }
    }
    assert(fits_groups(l, here, q, w, at));
    assert forall|path: Path, all: bool| #[trigger] path_fits(l, here, q, w, at, path, all) by {
        if let Some((a, steps)) = located(l, path) {
            lemma_input_named(l, path.of@);
        }
    }
    assert(fits_stages(l, here, q, w, at));
    assert(fits_own(l, here, q, w, at));
    assert(fits_tables(l, here, q, w, at));
}

} // verus!
