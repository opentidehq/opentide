//! What an input sets and unnests, made once more from the fields that the query's text has of its
//! variable ([`Lowering::lay_anew`]). The lowering sets a column where it reads one, one function at
//! a time, so that none of them says what there is in the end. This says it of a query whose fields
//! are all plain ([`reads_plainly`]): each column is that of a field of the text, and what is
//! unnested are the repeated fields on their way ([`is_laid`]). A column that the lowering read and
//! the text has no field for would be one that nobody asked for: then the whole query is a box.
//!
//! Verus: proved in #5246
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Text;
#[cfg(verus_keep_ghost)]
use opentide_yaral::reading::Path as Written;
use opentide_yaral::reading::{Kind, Line, Part, Query};
use vstd::prelude::*;

use super::Lowering;
#[cfg(verus_keep_ghost)]
use super::beside::beside;
use super::fields::{self, Input, Source};
#[cfg(verus_keep_ghost)]
use super::fits::{grows, has, input_grows, own_root, source_root};
#[cfg(verus_keep_ghost)]
use super::laid::{
    Depths, laid_out, lemma_opens_for_more, message_at, opens_for, plain_raw, under_of,
};
#[cfg(verus_keep_ghost)]
use super::meaning::asked::{Root, Step, Typing};
#[cfg(verus_keep_ghost)]
use super::meaning::fields::{prefix, step_of, steps_of};
#[cfg(verus_keep_ghost)]
use super::meaning::stages::reads;
#[cfg(verus_keep_ghost)]
use super::own::{of_a_time, typed_as};
use super::parts::{parts_of, takes_list};
#[cfg(verus_keep_ghost)]
use super::parts::{pointed, preorder, preorders};
#[cfg(verus_only)]
use super::plans::ends_there;
use super::plans::says_nothing_after;
use super::query::said;
#[cfg(verus_keep_ghost)]
use super::spelled::{all_said, below_root, own_name, read_name, walked, written_as};
#[cfg(verus_keep_ghost)]
use super::unnested::{Reading, column_of};

verus! {

/// Whether a field is one whose column [`fields::Input::read`] is proved to set: an event's, by
/// names alone, with no source before them and nowhere the seconds of a time.
pub(super) open spec fn path_plain(path: Written) -> bool {
    &&& path.known
    &&& path.of@.len() > 0
    &&& prefix(steps_of(path)) is None
    &&& plain_raw(path.steps@)
    &&& forall|k: int|
        0 <= k <= path.steps@.len() ==> !of_a_time(Root::Udm, #[trigger] steps_of(path).take(k))
    &&& own_name(written_as(walked(Root::Udm, path.steps@).steps)) != Some(("$time"@, true))
}

/// Whether a part is such a field, or reads none as a whole list or for each of its elements.
pub(super) open spec fn part_plain(part: Part) -> bool {
    match part.is {
        Kind::Field(path) => path_plain(path),
        Kind::Call(call) => !reads::takes_lists(call.name@),
        Kind::Column(..) | Kind::In(..) | Kind::Each(..) | Kind::List(_) => false,
        Kind::Write(_) | Kind::Broken(_) | Kind::Deep(..) => false,
        _ => true,
    }
}

/// The parts that some lines say.
pub(super) open spec fn said_parts(lines: Seq<Line>) -> Seq<Part>
    decreases lines.len(),
{
    if lines.len() == 0 {
        Seq::empty()
    } else {
        match super::started::said_by(lines.last()) {
            Some(part) => said_parts(lines.drop_last()) + preorder(part),
            None => said_parts(lines.drop_last()),
        }
    }
}

/// The parts of `events`, `match` and `outcome`, each with those in it, in the order of the text.
pub(super) open spec fn reading(query: Query) -> Seq<Part> {
    said_parts(query.events@) + preorders(reads::match_by(query)) + said_parts(query.outcome@)
}

/// Whether a part is plain and no field.
pub(super) open spec fn part_bare(part: Part) -> bool {
    part_plain(part) && !(part.is is Field)
}

/// Whether a query reads plain fields alone, none of them in its `condition` or behind it.
pub(super) open spec fn reads_plainly(query: Query) -> bool {
    &&& forall|k: int| 0 <= k < reading(query).len() ==> part_plain(#[trigger] reading(query)[k])
    &&& forall|k: int|
        0 <= k < said_parts(query.condition@).len() ==> part_bare(
            #[trigger] said_parts(query.condition@)[k],
        )
    &&& query.matched@.len() <= 1
    &&& ends_there(query)
}

/// Whether a field is the event's own id or time, which has no column here.
pub(super) open spec fn is_own(path: Written) -> bool {
    own_name(written_as(walked(Root::Udm, path.steps@).steps)) is Some
}

/// Whether a part is a field of a variable that has a column.
pub(super) open spec fn reads_of(part: Part, var: Text) -> bool {
    part.is matches Kind::Field(path) && path.of@ == var && !is_own(path)
}

/// The path that a part is.
pub(super) open spec fn field_in(part: Part) -> Written {
    match part.is {
        Kind::Field(path) => path,
        _ => arbitrary(),
    }
}

/// Whether some steps are those of a field that some parts have of a variable.
pub(super) open spec fn has_steps(parts: Seq<Part>, var: Text, steps: Seq<Step>) -> bool {
    exists|k: int|
        0 <= k < parts.len() && reads_of(#[trigger] parts[k], var) && steps_of(field_in(parts[k]))
            == steps
}

/// Whether some steps are those of the fields that some parts have of a variable.
pub(super) open spec fn are_steps_of(read: Seq<Seq<Step>>, parts: Seq<Part>, var: Text) -> bool {
    forall|steps: Seq<Step>| #[trigger] read.contains(steps) <==> has_steps(parts, var, steps)
}

/// Whether a column is that of one of some fields, or the list of a repeated field that is unnested
/// behind it.
pub(super) open spec fn is_column_of(
    depths: Depths,
    of: Typing,
    read: Seq<Seq<Step>>,
    d: int,
    name: Text,
) -> bool {
    ||| exists|steps: Seq<Step>| #[trigger]
        read.contains(steps) && name == column_of(of, Reading { under: steps, list: false })
    ||| exists|j: int| 0 <= j < depths[d].1@.len() && (#[trigger] depths[d].1@[j]).0@ == name
}

/// Whether every column is.
pub(super) open spec fn are_columns_of(depths: Depths, of: Typing, read: Seq<Seq<Step>>) -> bool {
    forall|d: int, k: int|
        0 <= d < depths.len() && 0 <= k < depths[d].0@.len() ==> is_column_of(
            depths,
            of,
            read,
            d,
            (#[trigger] depths[d].0@[k]).0@,
        )
}

/// The parts at some places.
pub(super) open spec fn picked(all: Seq<&Part>, order: Seq<usize>) -> Seq<Part> {
    Seq::new(order.len(), |n: int| *all[order[n] as int])
}

/// Where each part is picked, the fields of those picked are the fields of all.
proof fn lemma_picked_all(read: Seq<Seq<Step>>, all: Seq<&Part>, order: Seq<usize>, var: Text)
    requires
        are_steps_of(read, picked(all, order), var),
        forall|n: int| 0 <= n < order.len() ==> #[trigger] order[n] < all.len(),
        forall|k: int| 0 <= k < all.len() ==> order.contains(#[trigger] (k as usize)),
        all.len() <= usize::MAX,
    ensures
        are_steps_of(read, pointed(all), var),
{
    let parts = picked(all, order);
    assert forall|steps: Seq<Step>|
        has_steps(parts, var, steps) == #[trigger] has_steps(pointed(all), var, steps) by {
        if has_steps(parts, var, steps) {
            let n = choose|n: int|
                0 <= n < parts.len() && reads_of(#[trigger] parts[n], var) && steps_of(
                    field_in(parts[n]),
                ) == steps;
            assert(pointed(all)[order[n] as int] == parts[n]);
        }
        if has_steps(pointed(all), var, steps) {
            let k = choose|k: int|
                0 <= k < pointed(all).len() && reads_of(#[trigger] pointed(all)[k], var)
                    && steps_of(field_in(pointed(all)[k])) == steps;
            assert(order.contains(k as usize));
            let n = choose|n: int| 0 <= n < order.len() && order[n] == k as usize;
            assert(parts[n] == pointed(all)[k]);
        }
    }
}

/// What `Lowering::lay_one` has made of an input once it has set its columns: every column that it
/// had, and where the parts are plain no other than theirs.
#[verifier::spinoff_prover]
proof fn lemma_laid_one(
    old_one: Input,
    now: Input,
    made: Input,
    read: Seq<Seq<Step>>,
    names: Seq<String>,
    all: Seq<&Part>,
    order: Seq<usize>,
    laid: bool,
)
    requires
        now == (Input { depths: made.depths, ..old_one }),
        now.source is Events && made.source is Events,
        made.var@ == old_one.var@,
        forall|name: Text| #[trigger] old_one.sets(name) ==> made.sets(name),
        forall|name: Text| #[trigger] made.sets(name) ==> !beside(name),
        forall|d: int, k: int|
            0 <= d < made.depths@.len() && 0 <= k < made.depths@[d].0@.len() ==> is_said(
                made.depths@[d].1@,
                names,
                (#[trigger] made.depths@[d].0@[k]).0@,
            ),
        forall|n: int| 0 <= n < order.len() ==> #[trigger] order[n] < all.len(),
        forall|k: int| 0 <= k < all.len() ==> order.contains(#[trigger] (k as usize)),
        all.len() <= usize::MAX,
        laid ==> {
            &&& laid_out(made.depths@, message_at(made.source))
            &&& are_steps_of(read, picked(all, order), old_one.var@)
            &&& opens_for(made.depths@, message_at(made.source), read)
            &&& names.len() == read.len()
            &&& forall|j: int|
                0 <= j < read.len() ==> (#[trigger] names[j])@ == column_of(
                    message_at(made.source),
                    Reading { under: read[j], list: false },
                )
        },
    ensures
        input_grows(old_one, now),
        laid ==> is_laid(now, pointed(all)),
{
    assert(now.depths == made.depths);
    assert forall|name: Text| #[trigger] now.sets(name) implies made.sets(name) by {
        let (d, j) = choose|d: int, j: int|
            0 <= d < now.depths@.len() && 0 <= j < now.depths@[d].0@.len() && (
            #[trigger] now.depths@[d].0@[j]).0@ == name;
        assert(made.depths@[d].0@[j].0@ == name);
    }
    assert forall|name: Text| #[trigger] has(old_one, name) implies has(now, name) by {
        assert(old_one.sets(name));
        assert(made.sets(name));
        let (d, j) = choose|d: int, j: int|
            0 <= d < made.depths@.len() && 0 <= j < made.depths@[d].0@.len() && (
            #[trigger] made.depths@[d].0@[j]).0@ == name;
        assert(now.depths@[d].0@[j].0@ == name);
    }
    if laid {
        lemma_picked_all(read, all, order, old_one.var@);
        let of = message_at(made.source);
        assert forall|d: int, k: int|
            0 <= d < now.depths@.len() && 0 <= k < now.depths@[d].0@.len() implies is_column_of(
            now.depths@,
            of,
            read,
            d,
            (#[trigger] now.depths@[d].0@[k]).0@,
        ) by {
            let name = made.depths@[d].0@[k].0@;
            assert(is_said(made.depths@[d].1@, names, name));
            if exists|i: int| 0 <= i < names.len() && (#[trigger] names[i])@ == name {
                let i = choose|i: int| 0 <= i < names.len() && (#[trigger] names[i])@ == name;
                assert(read.contains(read[i]));
            }
        }
    }
}

/// Whether an input sets the columns of the fields that some parts have of its variable, and
/// unnests the repeated fields on their way, and no other.
pub(super) open spec fn is_laid(input: Input, parts: Seq<Part>) -> bool {
    &&& laid_out(input.depths@, message_at(input.source))
    &&& forall|name: Text| #[trigger] input.sets(name) ==> !beside(name)
    &&& exists|read: Seq<Seq<Step>>|
        are_steps_of(read, parts, input.var@) && #[trigger] opens_for(
            input.depths@,
            message_at(input.source),
            read,
        ) && are_columns_of(input.depths@, message_at(input.source), read)
}

/// A plain field is itself no seconds of a time.
pub(super) proof fn lemma_no_seconds(path: Written)
    ensures
        path_plain(path) ==> !of_a_time(Root::Udm, steps_of(path)),
{
    assert(steps_of(path).take(path.steps@.len() as int) =~= steps_of(path));
    assert(path_plain(path) ==> !of_a_time(
        Root::Udm,
        steps_of(path).take(path.steps@.len() as int),
    ));
}

/// The column that a plain field of an event is read from.
proof fn lemma_read_named(path: Written)
    requires
        path_plain(path),
    ensures
        read_name(walked(Root::Udm, path.steps@).steps, false) == column_of(
            message_at(Source::Events),
            Reading { under: steps_of(path), list: false },
        ),
{
    let raw = path.steps@;
    let under = steps_of(path);
    let typed = walked(Root::Udm, raw).steps;
    let n = raw.len() as int;
    assert(raw.map_values(|step: fields::Raw| step_of(step)) =~= under);
    super::own::lemma_first_steps(Root::Udm, raw, n);
    assert(typed.take(n) =~= typed);
    assert(under.take(n) =~= under);
    super::own::lemma_walked_repeats(Root::Udm, raw, n - 1);
    assert(typed.last() == typed[n - 1]);
}

/// One part more, and the steps of its field where it has a column.
proof fn lemma_steps_more(read: Seq<Seq<Step>>, parts: Seq<Part>, k: int, var: Text)
    requires
        0 <= k < parts.len(),
        are_steps_of(read, parts.take(k), var),
    ensures
        !reads_of(parts[k], var) ==> are_steps_of(read, parts.take(k + 1), var),
        reads_of(parts[k], var) ==> are_steps_of(
            read.push(steps_of(field_in(parts[k]))),
            parts.take(k + 1),
            var,
        ),
{
    let (had, now) = (parts.take(k), parts.take(k + 1));
    let one = steps_of(field_in(parts[k]));
    assert(now[k] == parts[k]);
    assert forall|steps: Seq<Step>|
        has_steps(now, var, steps) == (has_steps(had, var, steps) || (reads_of(parts[k], var) && one
            == steps)) by {
        if has_steps(had, var, steps) {
            let j = choose|j: int|
                0 <= j < had.len() && reads_of(#[trigger] had[j], var) && steps_of(field_in(had[j]))
                    == steps;
            assert(now[j] == had[j]);
        }
        if has_steps(now, var, steps) {
            let j = choose|j: int|
                0 <= j < now.len() && reads_of(#[trigger] now[j], var) && steps_of(field_in(now[j]))
                    == steps;
            if j < k {
                assert(now[j] == had[j]);
            }
        }
    }
    let more = read.push(one);
    assert forall|steps: Seq<Step>| #[trigger]
        more.contains(steps) == (read.contains(steps) || one == steps) by {
        if read.contains(steps) {
            let i = choose|i: int| 0 <= i < read.len() && read[i] == steps;
            assert(more[i] == steps);
        }
        assert(more[read.len() as int] == one);
        if more.contains(steps) {
            let i = choose|i: int| 0 <= i < more.len() && more[i] == steps;
            if i < read.len() {
                assert(read[i] == steps);
            }
        }
    }
}

/// Whether the rows of each input are events.
pub(super) open spec fn events_alone(inputs: Seq<Input>) -> bool {
    forall|i: int| 0 <= i < inputs.len() ==> (#[trigger] inputs[i]).source is Events
}

/// Whether every input is laid by what a query reads.
pub(super) open spec fn all_laid(l: Lowering, query: Query) -> bool {
    forall|i: int| 0 <= i < l.inputs@.len() ==> is_laid(#[trigger] l.inputs@[i], reading(query))
}

/// Whether a name is one of some, or that of a list.
pub(super) open spec fn is_said(
    lists: Seq<(String, String)>,
    names: Seq<String>,
    name: Text,
) -> bool {
    ||| exists|i: int| 0 <= i < names.len() && (#[trigger] names[i])@ == name
    ||| exists|j: int| 0 <= j < lists.len() && (#[trigger] lists[j]).0@ == name
}

/// The same of a lowering of a rule over events alone, where the query reads plain fields alone.
pub(super) open spec fn laid_anew(l: Lowering, query: Query) -> bool {
    !l.search && reads_plainly(query) && events_alone(l.inputs@) && l.profile.says().language
        == "yaral"@ ==> all_laid(l, query)
}

} // verus!
/// Whether a part may be a plain one ([`part_plain`]). What the reader never makes, as a name with
/// a dot in it, is not looked at.
#[verus_spec(r =>
    ensures
        part_plain(*part) ==> r,
)]
fn may_be_plain(part: &Part) -> bool {
    match &part.is {
        Kind::Field(path) => {
            proof! { lemma_no_seconds(*path); }
            let (root, raw) = fields::root_in(&Source::Events, path.steps.as_slice());
            path.known
                && !path.of.is_empty()
                && raw.len() == path.steps.len()
                && all_names(raw)
                && !fields::walk(root, raw).timed
        }
        Kind::Call(call) => {
            proof! { reveal_strlit("arrays."); }
            !takes_list(call.name.as_str()) && call.name.as_str() != "group"
        }
        Kind::Column(..)
        | Kind::In(..)
        | Kind::Each(..)
        | Kind::List(_)
        | Kind::Write(_)
        | Kind::Broken(_)
        | Kind::Deep(..) => false,
        _ => true,
    }
}

/// Whether some steps are names alone.
#[verus_spec(r =>
    ensures
        r == super::own::names_only(under_of(raw@)),
)]
fn all_names(raw: &[fields::Raw]) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= raw@.len(),
            forall|k: int| 0 <= k < i ==> (#[trigger] under_of(raw@)[k]) is Name,
        decreases raw@.len() - i,
    ))]
    while i < raw.len() {
        if !matches!(raw[i], fields::Raw::Name(_)) {
            proof! { assert(!(under_of(raw@)[i as int] is Name)); }
            return false;
        }
        i += 1;
    }
    true
}

/// Puts what some lines say at the end of `out`, each part with those in it.
#[verus_spec(
    ensures
        pointed(final(out)@) == pointed(old(out)@) + said_parts(lines@),
)]
fn lines_of<'p>(lines: &'p [Line], out: &mut Vec<&'p Part>) {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= lines@.len(),
            pointed(out@) == pointed(old(out)@) + said_parts(lines@.take(i as int)),
        decreases lines@.len() - i,
    ))]
    while i < lines.len() {
        if let Some(part) = said(&lines[i]) {
            parts_of(part, out);
        }
        proof! {
            assert(lines@.take(i + 1).drop_last() =~= lines@.take(i as int));
            assert(lines@.take(i + 1).last() == lines@[i as int]);
        }
        i += 1;
    }
    proof! { assert(lines@.take(i as int) =~= lines@); }
}

/// What a query reads, each part with those in it ([`reading`]).
#[verus_spec(r =>
    ensures
        query.matched@.len() <= 1 ==> pointed(r@) == reading(*query),
)]
fn all_of(query: &Query) -> Vec<&Part> {
    let mut out = Vec::new();
    lines_of(query.events.as_slice(), &mut out);
    proof_decl! { let ghost events = pointed(out@); }
    if let Some(of) = query.matched.first() {
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= of.by@.len(),
                pointed(out@) == events + preorders(of.by@.take(i as int)),
            decreases of.by@.len() - i,
        ))]
        while i < of.by.len() {
            parts_of(&of.by[i], &mut out);
            proof! {
                assert(of.by@.take(i + 1).drop_last() =~= of.by@.take(i as int));
                assert(of.by@.take(i + 1).last() == of.by@[i as int]);
            }
            i += 1;
        }
        proof! { assert(of.by@.take(i as int) =~= of.by@); }
    }
    lines_of(query.outcome.as_slice(), &mut out);
    out
}

/// Whether an input has a column of this name.
#[verus_spec(r =>
    ensures
        r == input.sets(name@),
)]
fn sets_name(input: &Input, name: &str) -> bool {
    let mut d = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            d <= input.depths@.len(),
            forall|e: int, k: int| 0 <= e < d && 0 <= k < input.depths@[e].0@.len() ==> (
                #[trigger] input.depths@[e].0@[k]).0@ != name@,
        decreases input.depths@.len() - d,
    ))]
    while d < input.depths.len() {
        let sets = &input.depths[d].0;
        let mut k = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                d < input.depths@.len(),
                sets@ == input.depths@[d as int].0@,
                k <= sets@.len(),
                forall|j: int| 0 <= j < k ==> (#[trigger] sets@[j]).0@ != name@,
            decreases sets@.len() - k,
        ))]
        while k < sets.len() {
            if sets[k].0.as_str() == name {
                proof! { assert(input.depths@[d as int].0@[k as int].0@ == name@); }
                return true;
            }
            k += 1;
        }
        d += 1;
    }
    false
}

/// Whether a name has a bracket, as that of a place or a key has.
#[verus_spec(r =>
    ensures
        r == beside(name@),
)]
fn is_beside(name: &str) -> bool {
    let len = name.unicode_len();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= len,
            len == name@.len(),
            forall|k: int| 0 <= k < i ==> #[trigger] name@[k] != '[',
        decreases len - i,
    ))]
    while i < len {
        if name.get_char(i) == '[' {
            return true;
        }
        i += 1;
    }
    false
}

/// Whether an input has a column of such a name.
#[verus_spec(r =>
    ensures
        !r ==> forall|name: Text| #[trigger] input.sets(name) ==> !beside(name),
)]
fn sets_beside(input: &Input) -> bool {
    let mut d = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            d <= input.depths@.len(),
            forall|e: int, k: int| 0 <= e < d && 0 <= k < input.depths@[e].0@.len() ==> !beside(
                (#[trigger] input.depths@[e].0@[k]).0@,
            ),
        decreases input.depths@.len() - d,
    ))]
    while d < input.depths.len() {
        let sets = &input.depths[d].0;
        let mut k = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                k <= sets@.len(),
                forall|j: int| 0 <= j < k ==> !beside((#[trigger] sets@[j]).0@),
            decreases sets@.len() - k,
        ))]
        while k < sets.len() {
            if is_beside(sets[k].0.as_str()) {
                return true;
            }
            k += 1;
        }
        d += 1;
    }
    false
}

/// Whether an input has a column that is none of some names, and no list that is unnested there.
#[verus_spec(r =>
    ensures
        !r ==> forall|d: int, k: int| 0 <= d < input.depths@.len() && 0 <= k
            < input.depths@[d].0@.len() ==> is_said(
            input.depths@[d].1@,
            names@,
            (#[trigger] input.depths@[d].0@[k]).0@,
        ),
)]
fn sets_other(input: &Input, names: &[String]) -> bool {
    let mut d = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            d <= input.depths@.len(),
            forall|e: int, k: int| 0 <= e < d && 0 <= k < input.depths@[e].0@.len() ==> is_said(
                input.depths@[e].1@,
                names@,
                (#[trigger] input.depths@[e].0@[k]).0@,
            ),
        decreases input.depths@.len() - d,
    ))]
    while d < input.depths.len() {
        let (sets, lists) = &input.depths[d];
        let mut k = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                k <= sets@.len(),
                forall|j: int| 0 <= j < k ==> is_said(lists@, names@, (#[trigger] sets@[j]).0@),
            decreases sets@.len() - k,
        ))]
        while k < sets.len() {
            if !is_one_said(lists.as_slice(), names, sets[k].0.as_str()) {
                return true;
            }
            k += 1;
        }
        d += 1;
    }
    false
}

/// Whether a name is one of some, or that of a list.
#[verus_spec(r =>
    ensures
        r == is_said(lists@, names@, name@),
)]
fn is_one_said(lists: &[(String, String)], names: &[String], name: &str) -> bool {
    let mut j = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            j <= names@.len(),
            forall|i: int| 0 <= i < j ==> (#[trigger] names@[i])@ != name@,
        decreases names@.len() - j,
    ))]
    while j < names.len() {
        if names[j].as_str() == name {
            return true;
        }
        j += 1;
    }
    let mut j = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            j <= lists@.len(),
            forall|i: int| 0 <= i < lists@.len() && i < j ==> (#[trigger] lists@[i]).0@ != name@,
        decreases lists@.len() - j,
    ))]
    while j < lists.len() {
        if lists[j].0.as_str() == name {
            return true;
        }
        j += 1;
    }
    false
}

/// Whether an input has every column that another has.
#[verus_spec(r =>
    ensures
        r ==> forall|name: Text| #[trigger] was.sets(name) ==> now.sets(name),
)]
fn sets_all(now: &Input, was: &Input) -> bool {
    let mut d = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            d <= was.depths@.len(),
            forall|e: int, k: int| 0 <= e < d && 0 <= k < was.depths@[e].0@.len() ==> now.sets(
                (#[trigger] was.depths@[e].0@[k]).0@,
            ),
        decreases was.depths@.len() - d,
    ))]
    while d < was.depths.len() {
        let sets = &was.depths[d].0;
        let mut k = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                k <= sets@.len(),
                forall|j: int| 0 <= j < k ==> now.sets((#[trigger] sets@[j]).0@),
            decreases sets@.len() - k,
        ))]
        while k < sets.len() {
            if !sets_name(now, sets[k].0.as_str()) {
                return false;
            }
            k += 1;
        }
        d += 1;
    }
    true
}

/// Whether a query may be one that reads plain fields alone ([`reads_plainly`]): `all` is what it
/// reads.
#[verus_spec(r =>
    ensures
        reads_plainly(*query) && pointed(all@) == reading(*query) ==> r,
)]
fn may_read_plainly(query: &Query, all: &[&Part]) -> bool {
    if query.matched.len() > 1 || !says_nothing_after(query) {
        return false;
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= all@.len(),
        decreases all@.len() - i,
    ))]
    while i < all.len() {
        if !may_be_plain(all[i]) {
            proof! { assert(pointed(all@)[i as int] == *all@[i as int]); }
            return false;
        }
        i += 1;
    }
    let mut last = Vec::new();
    lines_of(query.condition.as_slice(), &mut last);
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= last@.len(),
            pointed(last@) == said_parts(query.condition@),
        decreases last@.len() - i,
    ))]
    while i < last.len() {
        if matches!(last[i].is, Kind::Field(_)) || !may_be_plain(last[i]) {
            proof! { assert(pointed(last@)[i as int] == *last@[i as int]); }
            return false;
        }
        i += 1;
    }
    true
}

#[verus_verify]
impl Lowering<'_, '_> {
    /// Each input laid by the fields that the query has of its variable, where it reads plain ones
    /// alone. Not done where the lowering read a column that is none of those.
    #[verus_spec(r =>
        ensures
            *final(self) == (Lowering { inputs: final(self).inputs, ..*old(self) }),
            grows(*old(self), *final(self)),
            r ==> laid_anew(*final(self), *query),
    )]
    pub(super) fn lay_anew(&mut self, query: &Query) -> bool {
        let all = all_of(query);
        if self.search {
            return true;
        }
        if !may_read_plainly(query, all.as_slice()) {
            return true;
        }
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= self.inputs@.len(),
                *self == (Lowering { inputs: self.inputs, ..*old(self) }),
                grows(*old(self), *self),
                reads_plainly(*query) ==> pointed(all@) == reading(*query),
                forall|k: int| 0 <= k < self.inputs@.len() ==> (#[trigger] self.inputs@[k]).source
                    == old(self).inputs@[k].source,
                reads_plainly(*query) && events_alone(old(self).inputs@)
                    && old(self).profile.says().language == "yaral"@ ==> forall|k: int|
                    0 <= k < i ==> is_laid(#[trigger] self.inputs@[k], reading(*query)),
            decreases self.inputs@.len() - i,
        ))]
        while i < self.inputs.len() {
            proof! {
                if reads_plainly(*query) {
                    assert forall|k: int| 0 <= k < all@.len() implies part_plain(*#[trigger] all@[k]) by {
                        assert(pointed(all@)[k] == *all@[k]);
                    }
                }
            }
            if matches!(self.inputs[i].source, Source::Events) && !self.lay_one(i, all.as_slice()) {
                return false;
            }
            i += 1;
        }
        proof! {
            if events_alone(self.inputs@) {
                assert forall|k: int| 0 <= k < old(self).inputs@.len() implies (#[trigger] old(self).inputs@[k]).source is Events by {
                    assert(self.inputs@[k].source is Events);
                }
            }
        }
        true
    }

    /// The same of one input of events, where `all` is what the query reads.
    #[verus_spec(r =>
        requires
            input < old(self).inputs@.len(),
            old(self).inputs@[input as int].source is Events,
        ensures
            *final(self) == (Lowering { inputs: final(self).inputs, ..*old(self) }),
            final(self).inputs@.len() == old(self).inputs@.len(),
            forall|k: int| 0 <= k < old(self).inputs@.len() && k != input
                ==> #[trigger] final(self).inputs@[k] == old(self).inputs@[k],
            input_grows(old(self).inputs@[input as int], final(self).inputs@[input as int]),
            r && old(self).profile.says().language == "yaral"@ && (forall|k: int|
                0 <= k < all@.len() ==> part_plain(*#[trigger] all@[k])) ==> is_laid(
                final(self).inputs@[input as int],
                pointed(all@),
            ),
    )]
    fn lay_one(&mut self, input: usize, all: &[&Part]) -> bool {
        let was = &self.inputs[input];
        let mut made = Input::new(was.var.as_str(), Source::Events, was.at);
        proof_decl! { let ghost mut read = Seq::<Seq<Step>>::empty(); }
        let mut names: Vec<String> = Vec::new();
        let order = in_order(was, all);
        proof_decl! { let ghost parts = picked(all@, order@); }
        let mut k = 0;
        proof! { assert(parts.take(0) =~= Seq::<Part>::empty()); }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                input < self.inputs@.len(),
                *was == self.inputs@[input as int],
                k <= order@.len(),
                parts == picked(all@, order@),
                forall|n: int| 0 <= n < order@.len() ==> #[trigger] order@[n] < all@.len(),
                made.source is Events,
                made.var@ == was.var@,
                self.profile.says().language == "yaral"@ && (forall|k: int|
                    0 <= k < all@.len() ==> part_plain(*#[trigger] all@[k])) ==> {
                    &&& laid_out(made.depths@, message_at(made.source))
                    &&& are_steps_of(read, parts.take(k as int), was.var@)
                    &&& opens_for(made.depths@, message_at(made.source), read)
                    &&& names@.len() == read.len()
                    &&& forall|j: int| 0 <= j < read.len() ==> (#[trigger] names@[j])@ == column_of(
                        message_at(made.source),
                        Reading { under: read[j], list: false },
                    )
                },
            decreases order@.len() - k,
        ))]
        while k < order.len() {
            let part = all[order[k]];
            proof_decl! {
                let ghost laid = self.profile.says().language == "yaral"@ && (forall|k: int|
                    0 <= k < all@.len() ==> part_plain(*#[trigger] all@[k]));
                let ghost had = read;
            }
            proof! {
                assert(parts[k as int] == *part);
                if laid {
                    assert(part_plain(*part));
                    lemma_steps_more(had, parts, k as int, was.var@);
                }
            }
            match &part.is {
                Kind::Field(path) if path.of.as_str() == was.var.as_str() => {
                    let (root, raw) = fields::root_in(&Source::Events, path.steps.as_slice());
                    proof! {
                        assert(under_of(path.steps@) =~= steps_of(*path));
                        assert(path.steps@.map_values(|step: fields::Raw| step_of(step)) =~= steps_of(*path));
                    }
                    let typed = fields::walk(root, raw);
                    let name = fields::written(typed.steps.as_slice());
                    if !is_own_name(name.as_str()) {
                        let at = self.session.place(part.at);
                        proof_decl! { let ghost before = made; }
                        names.push(made.read(self.profile, &typed, false, at));
                        proof! {
                            let under = steps_of(*path);
                            if laid && path_plain(*path) {
                                assert(typed_as(typed.steps@, typed.zero, typed.list, typed.timed, own_root(before.source), path.steps@));
                                lemma_read_named(*path);
                                lemma_no_seconds(*path);
                                lemma_opens_for_more(
                                    made.depths@,
                                    before.depths@,
                                    message_at(made.source),
                                    under,
                                    under.len() as int,
                                    read,
                                );
                            }
                            read = read.push(under);
                        }
                    }
                }
                _ => {}
            }
            k += 1;
        }
        if !sets_all(&made, was) || sets_beside(&made) || sets_other(&made, names.as_slice()) {
            return false;
        }
        proof_decl! { let ghost old_one = *was; }
        self.inputs[input].depths = made.depths;
        proof! {
            let laid = self.profile.says().language == "yaral"@ && (forall|k: int|
                0 <= k < all@.len() ==> part_plain(*#[trigger] all@[k]));
            assert(parts.take(k as int) =~= parts);
            lemma_laid_one(
                old_one, self.inputs@[input as int], made, read, names@, all@, order@, laid,
            );
        }
        true
    }
}

/// The places of some parts in the order that their columns are set again: first those of the columns
/// that an input has, in its order, which does not depend on the order of the lines; then each.
#[verus_spec(r =>
    ensures
        forall|n: int| 0 <= n < r@.len() ==> #[trigger] r@[n] < all@.len(),
        forall|k: int| 0 <= k < all@.len() ==> r@.contains(#[trigger] (k as usize)),
        all@.len() <= usize::MAX,
)]
fn in_order(was: &Input, all: &[&Part]) -> Vec<usize> {
    let mut order: Vec<usize> = Vec::new();
    let names = names_of(was.var.as_str(), all);
    let mut d = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            d <= was.depths@.len(),
            names@.len() == all@.len(),
            forall|n: int| 0 <= n < order@.len() ==> #[trigger] order@[n] < all@.len(),
        decreases was.depths@.len() - d,
    ))]
    while d < was.depths.len() {
        let columns = &was.depths[d].0;
        let mut j = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                j <= columns@.len(),
                names@.len() == all@.len(),
                forall|n: int| 0 <= n < order@.len() ==> #[trigger] order@[n] < all@.len(),
            decreases columns@.len() - j,
        ))]
        while j < columns.len() {
            if let Some(k) = part_of(columns[j].0.as_str(), names.as_slice()) {
                order.push(k);
            }
            j += 1;
        }
        d += 1;
    }
    let mut k = 0;
    proof_decl! { let ghost first = order@.len() as int; }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            k <= all@.len(),
            order@.len() == first + k,
            forall|n: int| 0 <= n < order@.len() ==> #[trigger] order@[n] < all@.len(),
            forall|n: int| 0 <= n < k ==> #[trigger] order@[first + n] == n,
        decreases all@.len() - k,
    ))]
    while k < all.len() {
        order.push(k);
        k += 1;
    }
    proof! {
        assert forall|k: int| 0 <= k < all@.len() implies order@.contains(#[trigger] (k as usize)) by {
            assert(order@[first + k] == k);
        }
    }
    order
}

/// The columns that each of some parts may have, where it is a field of a variable: its own, and that
/// of an element of it.
#[verus_spec(r =>
    ensures
        r@.len() == all@.len(),
)]
fn names_of(var: &str, all: &[&Part]) -> Vec<Option<(String, String)>> {
    let mut names = Vec::new();
    let mut k = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            k <= all@.len(),
            names@.len() == k,
        decreases all@.len() - k,
    ))]
    while k < all.len() {
        names.push(match &all[k].is {
            Kind::Field(path) if path.of.as_str() == var => {
                let (root, raw) = fields::root_in(&Source::Events, path.steps.as_slice());
                let typed = fields::walk(root, raw);
                let name = fields::written(typed.steps.as_slice());
                let element = fields::glued("$element.", name.as_str(), "");
                Some((name, element))
            }
            _ => None,
        });
        k += 1;
    }
    names
}

/// The place of the first of some parts that may have a column of this name ([`names_of`]).
#[verus_spec(r =>
    ensures
        r matches Some(k) ==> k < names@.len(),
)]
fn part_of(column: &str, names: &[Option<(String, String)>]) -> Option<usize> {
    let mut k = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            k <= names@.len(),
        decreases names@.len() - k,
    ))]
    while k < names.len() {
        match &names[k] {
            Some((name, element)) if name.as_str() == column || element.as_str() == column => {
                return Some(k);
            }
            _ => {}
        }
        k += 1;
    }
    None
}

/// Whether a column is one that an event names itself.
#[verus_spec(r =>
    ensures
        r == (own_name(name@) is Some),
)]
fn is_own_name(name: &str) -> bool {
    name == "metadata.id"
        || name == "metadata.event_timestamp"
        || name == "metadata.event_timestamp.seconds"
}
