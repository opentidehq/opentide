//! That an input which is laid by the fields of a query's text ([`relaid::is_laid`]) sets and
//! unnests what the meaning says that the query reads of its variable (`fed::input_right`).
//!
//! The meaning goes by the reads of `events`, `match` and `outcome` (`copies::unnested`), the code
//! by the fields among their parts ([`relaid::reading`]). They are the same where each field is a
//! plain one ([`relaid::reads_plainly`]), and the meaning makes no copy for those that the code
//! leaves out, the event's own id and time.
//!
//! Only ghost code: a normal build has none of it.
use opentide_semantics::algebra::seqs::lemma_filter_has;
use opentide_semantics::value::{Text, one};
use opentide_yaral::reading::{Kind, Line, Part, Path, Query, Says};
use vstd::prelude::*;

use super::Lowering;
use super::fed::input_right;
use super::fields::Raw;
use super::laid::{Depths, copies_none, copying, goes_through, opens_for, read_through, unders};
use super::meaning::asked::{From, Root, Step, Typing};
use super::meaning::fields::{own_column, rootless, step_of, steps_of, takes_list, zero};
use super::meaning::stages::copies::unnested;
use super::meaning::stages::events::Ctx;
use super::meaning::stages::reads::{Use, all_uses, match_by, parts_of, reading_parts};
use super::own::{lemma_first_steps, names_only, repeated_at};
use super::parts::{children, lemma_preorder, preorder, preorders};
use super::read_rows::Reads;
use super::read_vars::{
    all_plain, has_use, lemma_reading_wanted, lines_plain, lists_plain, some_wanted, takes_none,
};
use super::relaid::{
    are_steps_of, events_alone, field_in, has_steps, is_laid, is_own, laid_anew, part_plain,
    path_plain, reading, reads_of, reads_plainly, said_parts,
};
use super::sourced::{Want, part_wanted, reads_wanted, use_wanted};
use super::spelled::{own_name, written_as};
use super::spelled::unique::{lemma_spelled_unique, spelled};
use super::spelled::walked;

verus! {

/// Whether a path is that of a field that some parts have of a variable.
pub(super) open spec fn has_path(parts: Seq<Part>, var: Text, path: Path) -> bool {
    path.of@ == var && exists|k: int|
        0 <= k < parts.len() && #[trigger] parts[k].is == Kind::Field(path)
}

/// Whether each part that is in a part, itself too, is plain.
pub(super) open spec fn within_plain(part: Part) -> bool {
    forall|k: int| 0 <= k < preorder(part).len() ==> part_plain(#[trigger] preorder(part)[k])
}

/// A part with plain parts alone reads no list of an `in` and nothing as a whole list.
proof fn lemma_within_plain(part: Part)
    requires
        within_plain(part),
    ensures
        all_plain(part),
        takes_none(part),
    decreases part,
{
    lemma_preorder(part);
    assert(preorder(part)[0] == part);
    assert(part_plain(part));
    assert forall|i: int|
        0 <= i < children(part).len() && is_smaller_than(children(part)[i], part) implies all_plain(
        #[trigger] children(part)[i],
    ) && takes_none(children(part)[i]) by {
        let one = children(part)[i];
        assert forall|k: int| 0 <= k < preorder(one).len() implies part_plain(
            #[trigger] preorder(one)[k],
        ) by {
            let at = lemma_in_preorders(children(part), i, k);
            assert(preorder(part)[at + 1] == preorders(children(part))[at]);
        }
        lemma_within_plain(one);
    }
}

/// A part in one of some parts is among all of theirs.
pub(super) proof fn lemma_in_preorders(parts: Seq<Part>, i: int, k: int) -> (at: int)
    requires
        0 <= i < parts.len(),
        0 <= k < preorder(parts[i]).len(),
    ensures
        0 <= at < preorders(parts).len(),
        preorders(parts)[at] == preorder(parts[i])[k],
    decreases parts.len(),
{
    let rest = parts.drop_last();
    if i < rest.len() {
        assert(rest[i] == parts[i]);
        lemma_in_preorders(rest, i, k)
    } else {
        preorders(rest).len() + k
    }
}

/// A part among all of some parts' is in one of them.
proof fn lemma_of_preorders(parts: Seq<Part>, at: int) -> (r: (int, int))
    requires
        0 <= at < preorders(parts).len(),
    ensures
        0 <= r.0 < parts.len(),
        0 <= r.1 < preorder(parts[r.0]).len(),
        preorders(parts)[at] == preorder(parts[r.0])[r.1],
    decreases parts.len(),
{
    let rest = parts.drop_last();
    if at < preorders(rest).len() {
        let r = lemma_of_preorders(rest, at);
        assert(rest[r.0] == parts[r.0]);
        r
    } else {
        (parts.len() - 1, at - preorders(rest).len())
    }
}

/// What some lines say is what their parts are, one after the other.
proof fn lemma_said_parts(lines: Seq<Line>)
    requires
        lines_plain(lines),
    ensures
        said_parts(lines) == preorders(parts_of(lines)),
    decreases lines.len(),
{
    if lines.len() > 0 {
        let rest = lines.drop_last();
        assert forall|k: int| 0 <= k < rest.len() implies match (#[trigger] rest[k]).says {
            Says::Part(part) => all_plain(part),
            Says::Outer(on) => on is None,
            _ => true,
        } by {
            assert(rest[k] == lines[k]);
        }
        assert(lines[lines.len() - 1] == lines.last());
        lemma_said_parts(rest);
        if let Says::Part(part) = lines.last().says {
            assert(parts_of(lines).drop_last() =~= parts_of(lines.drop_last()));
        }
    }
}

/// The parts of some parts and of others are those of all of them.
proof fn lemma_preorders_add(a: Seq<Part>, b: Seq<Part>)
    ensures
        preorders(a + b) == preorders(a) + preorders(b),
    decreases b.len(),
{
    if b.len() == 0 {
        assert(a + b =~= a);
    } else {
        assert((a + b).drop_last() =~= a + b.drop_last());
        lemma_preorders_add(a, b.drop_last());
        assert(preorders(a + b) =~= preorders(a) + preorders(b));
    }
}

/// Of some parts one is the path's field just where one of them reads it.
proof fn lemma_path_wanted(parts: Seq<Part>, path: Path)
    ensures
        has_path(preorders(parts), path.of@, path) == some_wanted(parts, Want::Read(path)),
{
    let all = preorders(parts);
    let w = Want::Read(path);
    if has_path(all, path.of@, path) {
        let at = choose|k: int| 0 <= k < all.len() && #[trigger] all[k].is == Kind::Field(path);
        let (i, k) = lemma_of_preorders(parts, at);
        assert(part_wanted(preorder(parts[i])[k], w));
        assert(reads_wanted(parts[i], w));
    }
    if some_wanted(parts, w) {
        let i = choose|i: int| 0 <= i < parts.len() && reads_wanted(#[trigger] parts[i], w);
        let k = choose|k: int|
            0 <= k < preorder(parts[i]).len() && part_wanted(#[trigger] preorder(parts[i])[k], w);
        let at = lemma_in_preorders(parts, i, k);
        assert(all[at].is == Kind::Field(path));
    }
}

/// The paths that make copies of the events of a variable are those of its fields, each a plain one.
pub(super) proof fn lemma_unnested_read(query: Query, var: Text)
    requires
        reads_plainly(query),
        lists_plain(query),
    ensures
        forall|path: Path| #[trigger]
            unnested(query, var).contains(path) <==> has_path(reading(query), var, path),
        forall|path: Path| #[trigger] has_path(reading(query), var, path) ==> path_plain(path),
{
    let parts = reading_parts(query);
    let all = reading(query);
    let uses = all_uses(parts);
    let (events, by, outcome) = (
        parts_of(query.events@),
        match_by(query),
        parts_of(query.outcome@),
    );
    lemma_said_parts(query.events@);
    lemma_said_parts(query.outcome@);
    lemma_preorders_add(events, by);
    lemma_preorders_add(events + by, outcome);
    assert(all == preorders(parts));
    assert forall|i: int| 0 <= i < parts.len() implies takes_none(#[trigger] parts[i]) by {
        assert forall|k: int| 0 <= k < preorder(parts[i]).len() implies part_plain(
            #[trigger] preorder(parts[i])[k],
        ) by {
            let at = lemma_in_preorders(parts, i, k);
            assert(part_plain(all[at]));
        }
        lemma_within_plain(parts[i]);
    }
    lemma_reading_wanted(query, Want::Listed);
    lemma_reading_wanted(query, Want::Misnamed);
    assert(!some_wanted(parts, Want::Listed) && !some_wanted(parts, Want::Misnamed));
    let pick = |u: Use| u.var == var && !u.listed && u.path is Some;
    let path_of = |u: Use| u.path->Some_0;
    let some = uses.filter(pick);
    assert(unnested(query, var) == some.map_values(path_of));
    assert forall|path: Path| #[trigger]
        unnested(query, var).contains(path) == has_path(all, var, path) by {
        let w = Want::Read(path);
        lemma_reading_wanted(query, w);
        lemma_path_wanted(parts, path);
        if unnested(query, var).contains(path) {
            let n = choose|n: int| 0 <= n < some.len() && some.map_values(path_of)[n] == path;
            let u = some[n];
            assert(some.contains(u));
            lemma_filter_has(uses, pick, u);
            assert(pick(u) && uses.contains(u));
            let k = choose|k: int| 0 <= k < uses.len() && uses[k] == u;
            assert(!use_wanted(uses[k], Want::Misnamed));
            assert(use_wanted(uses[k], w));
            assert(has_use(uses, w));
        }
        if has_path(all, var, path) {
            assert(has_path(all, path.of@, path));
            assert(has_use(uses, w));
            let k = choose|k: int| 0 <= k < uses.len() && use_wanted(#[trigger] uses[k], w);
            let u = uses[k];
            assert(!use_wanted(u, Want::Listed));
            assert(pick(u));
            lemma_filter_has(uses, pick, u);
            assert(some.contains(u));
            let n = choose|n: int| 0 <= n < some.len() && some[n] == u;
            assert(some.map_values(path_of)[n] == path);
        }
    }
}

/// A plain path is the event's own id or time by its column's name where the source says so.
pub(super) proof fn lemma_own_read(path: Path)
    requires
        path_plain(path),
    ensures
        is_own(path) == own_column(From::Events, steps_of(path)) is Some,
        own_name(written_as(walked(Root::Udm, path.steps@).steps)) matches Some((name, seconds))
            ==> !seconds && own_column(From::Events, steps_of(path)) == Some(name),
{
    reveal_strlit("metadata");
    reveal_strlit("id");
    reveal_strlit("event_timestamp");
    reveal_strlit("metadata.id");
    reveal_strlit("metadata.event_timestamp");
    reveal_strlit("$id");
    reveal_strlit("$time");
    reveal_with_fuel(spelled, 3);
    let steps = steps_of(path);
    let walk = walked(Root::Udm, path.steps@).steps;
    let n = path.steps@.len() as int;
    lemma_first_steps(Root::Udm, path.steps@, n);
    assert(path.steps@.map_values(|step: Raw| step_of(step)) =~= steps);
    assert(walk.take(n) =~= walk);
    assert(steps.take(n) =~= steps);
    let id = seq![Step::Name("metadata"@), Step::Name("id"@)];
    let time = seq![Step::Name("metadata"@), Step::Name("event_timestamp"@)];
    assert(id.drop_last() =~= seq![Step::Name("metadata"@)]);
    assert(time.drop_last() =~= seq![Step::Name("metadata"@)]);
    assert(id.drop_last().drop_last() =~= Seq::<Step>::empty());
    assert(spelled(id) =~= "metadata.id"@);
    assert(spelled(time) =~= "metadata.event_timestamp"@);
    if spelled(steps) == "metadata.id"@ {
        lemma_spelled_unique(steps, id);
    }
    if spelled(steps) == "metadata.event_timestamp"@ {
        lemma_spelled_unique(steps, time);
    }
    if own_column(From::Events, steps) is Some {
        assert(steps =~= id || steps =~= time);
    }
}

/// A plain path that goes through a repeated field is one that the meaning makes copies for.
proof fn lemma_way_copies(path: Path, k: int)
    requires
        path_plain(path),
        !is_own(path),
        0 <= k < steps_of(path).len(),
        repeated_at(super::laid::message_at(super::fields::Source::Events), steps_of(path), k),
    ensures
        !copies_none(From::Events, path),
{
    lemma_own_read(path);
    let steps = steps_of(path);
    assert(rootless(steps) == steps);
    assert(names_only(steps));
    if takes_list(steps.skip(k + 1)) {
        assert(steps.skip(k + 1)[0] == steps[k + 1]);
    }
}

/// The repeated fields on the way of the paths that the meaning makes copies for are those on the
/// way of the fields that the code reads.
#[verifier::spinoff_prover]
proof fn lemma_same_way(query: Query, var: Text, read: Seq<Seq<Step>>, list: Seq<Step>)
    requires
        reads_plainly(query),
        lists_plain(query),
        are_steps_of(read, reading(query), var),
    ensures
        ({
            let of = super::laid::message_at(super::fields::Source::Events);
            let meant = unders(copying(From::Events, unnested(query, var)));
            read_through(of, read, list) == read_through(of, meant, list)
        }),
{
    let of = super::laid::message_at(super::fields::Source::Events);
    let all = unnested(query, var);
    let some = copying(From::Events, all);
    let meant = unders(some);
    let parts = reading(query);
    lemma_unnested_read(query, var);
    let pick = |p: Path| !copies_none(From::Events, p);
    assert(some == all.filter(pick));

    if read_through(of, read, list) {
        let (i, k) = choose|i: int, k: int| goes_through(of, read, list, i, k);
        let steps = read[i];
        assert(read.contains(steps));
        assert(has_steps(parts, var, steps));
        let j = choose|j: int|
            0 <= j < parts.len() && reads_of(#[trigger] parts[j], var) && steps_of(
                field_in(parts[j]),
            ) == steps;
        let path = field_in(parts[j]);
        assert(parts[j].is == Kind::Field(path));
        assert(has_path(parts, var, path));
        assert(all.contains(path));
        lemma_way_copies(path, k);
        lemma_filter_has(all, pick, path);
        assert(some.contains(path));
        let n = choose|n: int| 0 <= n < some.len() && some[n] == path;
        assert(meant[n] == rootless(steps_of(path)));
        assert(goes_through(of, meant, list, n, k));
    }
    if read_through(of, meant, list) {
        let (i, k) = choose|i: int, k: int| goes_through(of, meant, list, i, k);
        let path = some[i];
        assert(some.contains(path));
        lemma_filter_has(all, pick, path);
        assert(all.contains(path) && !copies_none(From::Events, path));
        assert(has_path(parts, var, path));
        lemma_own_read(path);
        let steps = steps_of(path);
        assert(meant[i] == steps);
        let j = choose|j: int| 0 <= j < parts.len() && #[trigger] parts[j].is == Kind::Field(path);
        assert(reads_of(parts[j], var));
        assert(has_steps(parts, var, steps));
        assert(read.contains(steps));
        let n = choose|n: int| 0 <= n < read.len() && read[n] == steps;
        assert(goes_through(of, read, list, n, k));
    }
}

/// An input that is laid by the query's text is right for what the meaning reads of its variable.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_input_right(l: Lowering, ctx: Ctx, i: int, r: Reads)
    requires
        0 <= i < l.inputs@.len(),
        r.input == l.inputs@[i],
        l.inputs@[i].source is Events,
        is_laid(l.inputs@[i], reading(ctx.query)),
        reads_plainly(ctx.query),
        lists_plain(ctx.query),
        r.came is Events,
        r.q.env == r.world.env,
        one(zero(r.q, Typing::Unknown)) == zero(r.q, Typing::Unknown),
    ensures
        input_right(ctx, l.inputs@[i].var@, r),
{
    let var = l.inputs@[i].var@;
    let input = l.inputs@[i];
    let of = super::laid::message_at(input.source);
    let read = choose|read: Seq<Seq<Step>>|
        are_steps_of(read, reading(ctx.query), var) && #[trigger] opens_for(
            input.depths@,
            of,
            read,
        );
    let all = unnested(ctx.query, var);
    let meant = unders(copying(r.came, all));
    assert forall|list: Seq<Step>|
        read_through(of, read, list) == #[trigger] read_through(of, meant, list) by {
        lemma_same_way(ctx.query, var, read, list);
    }
    assert(opens_for(input.depths@, of, meant));
    lemma_unnested_read(ctx.query, var);
    assert forall|n: int| 0 <= n < all.len() && !copies_none(r.came, #[trigger] all[n]) implies {
        &&& super::node_rows::copied_plainly(r.came, super::fits::own_root(input.source), all[n])
        &&& super::spelled::unique::reader_steps(rootless(steps_of(all[n])))
    } by {
        assert(all.contains(all[n]));
        assert(has_path(reading(ctx.query), var, all[n]));
        assert(path_plain(all[n]));
    }
}

} // verus!
