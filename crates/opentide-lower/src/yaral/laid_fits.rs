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
use opentide_semantics::value::{Record, Text, Value, column, one};
use opentide_yaral::reading::{Part, Path};
use vstd::prelude::*;

use super::beside::{beside, lemma_own_has, own_of};
use super::event_rows::{Layout, event_shaped, laid, opens_well, reads_well, whole_of};
use super::fields::{Input, Raw};
use super::fits::{input_of, located, own_under, path_fits, plain, reader_path, source_root};
use super::laid::{goes_through, layout_of, message_at, opens_at, opens_for, read_through};
use super::meaning::asked::{Asked, From, Root, Step, Typing};
use super::meaning::fields::{
    elements, prefix, read_at, rootless, seen, start, step_of, steps_of,
};
use super::meaning::stages::copies::Copy;
use super::node_rows::{lemma_copy_fits, level_as, made_as, row_of_copy, seen_as};
use super::opened::{behind, items, last_open, raw};
use super::own::{
    lemma_first_steps, lemma_list_told, lemma_walked_repeats, names_only, of_a_time, repeated_at,
    shaped, told_of,
};
use super::own_rows::lemma_own_fits;
use super::relaid::{
    are_columns_of, are_steps_of, field_in, has_steps, is_column_of, is_laid, is_own, part_plain,
    path_plain, reads_of,
};
use super::spelled::unique::{
    lemma_spelled_not_dollar, lemma_spelled_unique, reader_steps, spelled,
};
use super::spelled::{below_root, ends_repeated, own_name, read_name, walked, written_as};
use super::unnested::{
    Reading, column_of, depth_of, element_of, lemma_column_unique, level_of, readable, shaped_in,
};
use super::{Ctx, Lowering};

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

} // verus!
