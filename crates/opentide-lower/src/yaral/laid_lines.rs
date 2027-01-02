//! That the lowering can read the lines about an input (`ordinary::lines_ready`), where the lines
//! compare plain fields of its events with literals and each field that they read has one value.
//!
//! Only ghost code: a normal build has none of it.
use opentide_semantics::env::Tuple;
use opentide_semantics::value::{Text, Value};
use opentide_yaral::reading::{Kind, Line, Part, Path, Query, Says};
use vstd::prelude::*;

use super::columns::reads_column;
use super::compare::single;
use super::fits::{input_of, located, stands_here, unstripped};
use super::spelled::walked;
use super::laid_fits::run_fits;
use super::laid_right::{lemma_in_preorders, lemma_own_read};
use super::lone::{field_of, own_line, reads_only};
use super::meaning::fields::{field_value, looked, own_column, record, rootless, seen, steps_of};
use super::meaning::asked::{Asked, From, Root};
use super::meaning::stages::events::{Bound, Ctx as Pages, source_of};
use super::ordinary::{
    Made, assigned_once, cols_of, compared, finds_inputs, leaves_read, lemma_lines_ready,
    lines_ready, literal_compared, literal_lines, made_right, only, ordinary_lines, own_ask,
    own_held, path_read, paths_read, var_of,
};
use super::parts::{children, lemma_child_below, preorder, preorders};
use super::read_rows::{Reads, bare_row};
use super::relaid::{is_own, part_plain, path_plain, reading, reads_plainly, said_parts};
use super::started::said_by;
use super::stood::{bare_ask, defined, is_line, is_test, lemma_aside, line_at, plain_lines};
use super::{Ctx, Lowering};

verus! {

/// Whether a part has a field in it.
pub(super) open spec fn has_field(part: Part, path: Path) -> bool {
    exists|k: int|
        0 <= k < preorder(part).len() && (#[trigger] preorder(part)[k]).is == Kind::Field(path)
}

/// Whether each field that a line reads of an event has one value there: no list and no record, and
/// the id and the time of the event are there.
pub(super) open spec fn lines_valued(ctx: Pages, v: Text, b: Bound) -> bool {
    forall|e: int, path: Path|
        #![trigger has_field(line_at(ctx.query, e), path)]
        is_line(ctx.query, e) && has_field(line_at(ctx.query, e), path) && path.of@ == v ==> {
            let q = bare_ask(ctx, only(v, b));
            &&& single(field_value(q, path))
            &&& own_column(From::Events, steps_of(path)) matches Some(name) ==> !(looked(
                record(seen(q, v)),
                name,
            ) is Missing)
        }
}

/// Each part of what a line says is among those of all lines.
proof fn lemma_in_lines(lines: Seq<Line>, e: int, k: int) -> (at: int)
    requires
        0 <= e < lines.len(),
        lines[e].says is Part,
        0 <= k < preorder(said_by(lines[e])->0).len(),
    ensures
        0 <= at < said_parts(lines).len(),
        said_parts(lines)[at] == preorder(said_by(lines[e])->0)[k],
    decreases lines.len(),
{
    let rest = lines.drop_last();
    if e < rest.len() {
        assert(rest[e] == lines[e]);
        lemma_in_lines(rest, e, k)
    } else {
        said_parts(rest).len() + k
    }
}

/// The field of a line of a query that reads plain fields is plain.
proof fn lemma_line_plain(query: Query, e: int, path: Path)
    requires
        reads_plainly(query),
        is_line(query, e),
        has_field(line_at(query, e), path),
    ensures
        path_plain(path),
{
    let part = line_at(query, e);
    let k = choose|k: int|
        0 <= k < preorder(part).len() && (#[trigger] preorder(part)[k]).is == Kind::Field(path);
    let at = lemma_in_lines(query.events@, e, k);
    assert(reading(query)[at] == preorder(part)[k]);
    assert(part_plain(reading(query)[at]));
}

/// A field in a part right under another is in that one too.
proof fn lemma_child_field(part: Part, i: int, path: Path)
    requires
        0 <= i < children(part).len(),
        has_field(children(part)[i], path),
    ensures
        has_field(part, path),
{
    super::parts::lemma_preorder(part);
    let child = children(part)[i];
    let k = choose|k: int|
        0 <= k < preorder(child).len() && (#[trigger] preorder(child)[k]).is == Kind::Field(path);
    let at = lemma_in_preorders(children(part), i, k);
    assert(preorder(part)[at + 1] == preorder(child)[k]);
}

/// A field is in itself.
proof fn lemma_self_field(part: Part, path: Path)
    requires
        part.is == Kind::Field(path),
    ensures
        has_field(part, path),
{
    super::parts::lemma_preorder(part);
    assert(preorder(part)[0] == part);
}

/// Where the lowering reads each field of a part, it reads each comparison in it.
proof fn lemma_leaves_read(l: Lowering, i: int, q: Asked, part: Part, v: Text)
    requires
        reads_only(part, v),
        forall|path: Path| #[trigger]
            has_field(part, path) && path.of@ == v ==> path_read(l, i, q, path),
    ensures
        leaves_read(l, i, q, part),
    decreases part,
{
    if part.is is And || part.is is Or || part.is is Not {
        assert forall|k: int|
            0 <= k < children(part).len() && is_smaller_than(
                children(part)[k],
                part,
            ) implies leaves_read(l, i, q, #[trigger] children(part)[k]) by {
            let child = children(part)[k];
            assert forall|path: Path| #[trigger]
                has_field(child, path) && path.of@ == v implies path_read(l, i, q, path) by {
                lemma_child_field(part, k, path);
            }
            lemma_leaves_read(l, i, q, child, v);
        }
    } else if let Some(path) = literal_compared(part) {
        let a = children(part)[0];
        assert(a.is == Kind::Field(path));
        lemma_child_below(part, 0);
        assert(reads_only(a, v));
        lemma_self_field(a, path);
        lemma_child_field(part, 0, path);
    }
}

/// The lowering reads a plain field of an input of events that has one value.
#[verifier::spinoff_prover]
proof fn lemma_path_read(l: Lowering, i: int, q: Asked, path: Path)
    requires
        0 <= i < l.inputs@.len(),
        i <= usize::MAX,
        l.inputs@[i].source is Events,
        input_of(l, path.of@) == Some(i),
        path_plain(path),
        single(field_value(q, path)),
        own_column(From::Events, steps_of(path)) matches Some(name) ==> !(looked(
            record(seen(q, path.of@)),
            name,
        ) is Missing),
    ensures
        path_read(l, i, q, path),
{
    lemma_own_read(path);
    let steps = steps_of(path);
    assert(rootless(steps) == steps);
    assert(super::spelled::below_root(path.steps@) == path.steps@);
    assert(!super::fields::keyed(path.steps@)) by {
        assert forall|k: int| 0 <= k < path.steps@.len() implies !((
        #[trigger] path.steps@[k]) is Key) by {
            assert(steps[k] is Name);
        }
    }
    assert(super::fits::rooted(l, path));
    assert(super::fits::reader_path(path));
    assert(unstripped(l, path));
    assert(located(l, path) == Some((i, walked(Root::Udm, path.steps@).steps)));
    assert(stands_here(l, Ctx::Below(i as usize), q, i));
    assert(reads_column(l, path, false, Ctx::Below(i as usize), q));
}

/// The lowering can read the lines about an input of events.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_laid_ready(m: Made, ctx: Pages, i: int, r: Reads)
    requires
        made_right(m, ctx.query),
        plain_lines(ctx.query),
        ordinary_lines(ctx.query),
        literal_lines(ctx.query),
        finds_inputs(m.was, ctx.query),
        assigned_once(ctx.query),
        reads_plainly(ctx.query),
        0 <= i < m.was.inputs@.len(),
        i < m.l.inputs@.len(),
        i <= usize::MAX,
        !m.l.search,
        m.l.inputs@[i].source is Events,
        input_of(m.l, var_of(m, i)) == Some(i),
        forall|t: Tuple, b: Bound| #[trigger]
            bare_row(r, t, b) ==> lines_valued(ctx, var_of(m, i), b),
    ensures
        lines_ready(m, ctx, i, r),
{
    hide(made_right);
    hide(plain_lines);
    hide(ordinary_lines);
    hide(literal_lines);
    hide(finds_inputs);
    hide(assigned_once);
    hide(bare_row);
    hide(path_read);
    hide(leaves_read);
    hide(own_held);
    hide(reads_plainly);
    hide(path_plain);
    let (cols, v) = (cols_of(m, i), var_of(m, i));
    assert forall|t: Tuple, b: Bound, n: int, e: int|
        #![trigger bare_row(r, t, b), own_ask(ctx, v, b, cols, n), line_at(ctx.query, e)]
        bare_row(r, t, b) && 0 <= n <= cols.len() && is_line(ctx.query, e) implies match defined(
        line_at(ctx.query, e),
    ) {
        Some((_, path)) => path.of@ == v ==> path_read(
            m.l,
            i,
            own_ask(ctx, v, b, cols, n),
            path,
        ),
        None => compared(line_at(ctx.query, e)) matches Some(path) && (path.of@ == v
            ==> path_read(m.l, i, own_ask(ctx, v, b, cols, n), path) && leaves_read(
            m.l,
            i,
            own_ask(ctx, v, b, cols, n),
            line_at(ctx.query, e),
        )),
    } by {
        let part = line_at(ctx.query, e);
        let q = own_ask(ctx, v, b, cols, n);
        assert forall|path: Path| #[trigger]
            has_field(part, path) && path.of@ == v implies path_read(m.l, i, q, path) by {
            lemma_line_plain(ctx.query, e, path);
            lemma_aside(ctx, only(v, b), own_held(ctx, v, b, cols, n), path);
            assert(seen(q, v) == seen(bare_ask(ctx, only(v, b)), v));
            lemma_path_read(m.l, i, q, path);
        }
        match defined(part) {
            Some((_, path)) => {
                let k = choose|k: int|
                    0 <= k < children(part).len() && (#[trigger] children(part)[k]).is
                        == Kind::Field(path);
                lemma_self_field(children(part)[k], path);
                lemma_child_field(part, k, path);
            },
            None => {
                assert(compared(part) is Some) by {
                    reveal(ordinary_lines);
                    assert(is_test(ctx.query, e));
                }
                let path = compared(part)->0;
                assert(own_line(part, path));
                if path.of@ == v {
                    assert(has_field(part, path));
                    lemma_leaves_read(m.l, i, q, part, v);
                }
            },
        }
    }
    lemma_lines_ready(m, ctx, i, r);
}

} // verus!
