//! A grouped field of Search (`ip`, `hostname`, …): the word that stands for
//! several fields, and their table.
//!
//! What is proved: `ip = "10.0.0.1"` holds where a value of one of the word's fields is
//! that text, and `!=` where none is ([`of_word`]). Not proved: the word beside a regular
//! expression or in a list ([`Lowering::word_among`]).

use opentide_core::ByteSpan;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::split;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value, column, listed, one};
use opentide_yaral::reading::{Kind, Part, Within};
#[cfg(verus_keep_ghost)]
use opentide_yaral::reading::{Path as WrittenPath, Sign};
use vstd::prelude::*;
use vstd::slice::slice_subrange;

#[cfg(verus_keep_ghost)]
use super::columns::{lemma_one_grew, lemma_path_worth, lemma_placed, reads_column};
use super::compare::Compare;
#[cfg(verus_keep_ghost)]
use super::compare::{sign_of, single};
#[cfg(verus_keep_ghost)]
use super::each::{are_items, lemma_items};
#[cfg(verus_keep_ghost)]
use super::expr::{lemma_placed_true, lemma_placed_worth, lemma_still};
use super::fields::{self, Raw};
#[cfg(verus_keep_ghost)]
use super::fits::{
    fits, grows, here, input_grows, input_of, lemma_fits_fewer, lemma_same_input, listing, located,
    read_term, value_under,
};
use super::funcs::string_of;
#[cfg(verus_keep_ghost)]
use super::kinds::text_written;
#[cfg(verus_keep_ghost)]
use super::meaning::asked::{Asked, Root, Seen, Step};
#[cfg(verus_keep_ghost)]
use super::meaning::fields::{
    elements, field_value, grouped_list, grouped_names, looked, name_steps, or_zero, prefix,
    reached, record, seen, start, step_of, steps_of, typed_after, whole, zero,
};
#[cfg(verus_keep_ghost)]
use super::meaning::functions::letter_case;
#[cfg(verus_keep_ghost)]
use super::meaning::{equal, grouped_holds};
use super::nested::Sought;
#[cfg(verus_keep_ghost)]
use super::nested::{
    fair, first_from, hit, hit_at, lemma_first_from, lemma_flat_hit, lemma_hit_one,
    lemma_hit_through, lemma_is_first, lemma_singles_through, lemma_some_worth, lemma_tracks_on,
    lemma_type_on, some_hit, tracks,
};
#[cfg(verus_keep_ghost)]
use super::own::{
    dotted_all, lemma_dotted_all, lemma_list_reached, lemma_not_empty, lemma_value_told,
    lemma_walked_repeats, names_only, of_a_time, repeated_at, told_of,
};
#[cfg(verus_keep_ghost)]
use super::spelled::unique::{reader_steps, spelled};
#[cfg(verus_keep_ghost)]
use super::spelled::{Said, all_said, own_name, said, walk_step, walked, written_as};
use super::{Ctx, Lowering};
#[cfg(verus_keep_ghost)]
use crate::called::lemma_find;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Predicate, Term};
#[cfg(verus_keep_ghost)]
use crate::made::{each_says, lemma_dressed, says};
#[cfg(verus_keep_ghost)]
use crate::told::{alike, lemma_any_tells, lemma_not_tells, tells, true_when, worth};

verus! {

/// Whether a part is `=` or `!=` of a grouped field, in the lower case that the pages write
/// it in, and a text with one reading that is not empty. With another word the vendor is
/// asked (a box), as with an empty text.
pub(super) open spec fn of_word(part: Part) -> bool {
    part.is matches Kind::Compare(left, sign, right, _) && {
        &&& sign is Eq || sign is Ne
        &&& left.is matches Kind::Word(name) && grouped_names(name@) is Some
        &&& text_written(*right) matches Some(text) && text.len() > 0
    }
}

/// Whether an event has one of a word's fields as the schema says: an event that is there;
/// names that the reader makes, none a source's, nor one that the source names itself, nor
/// the seconds of a time, down to a text; the outermost list as a list, or no list and one
/// value; and each of its elements [`fair`]. The names are those of the search syntax
/// reference, for which the schema says so.
pub(super) open spec fn field_ready(q: Asked, name: Text) -> bool {
    let of = seen(q, Seq::empty());
    let (from, under) = (start(Root::Udm), name_steps(name));
    let k = first_from(from, under, 0);
    &&& reader_steps(under)
    &&& prefix(under) is None
    &&& typed_after(from, under) is Text
    &&& !of_a_time(Root::Udm, under)
    &&& if k >= under.len() {
        &&& own_name(spelled(under)) is None
        &&& told_of(of, Root::Udm, under, false)
        &&& single(column(Value::Map(of.event), spelled(under)))
    } else {
        let list = under.take(k + 1);
        let items = elements(column(Value::Map(of.event), spelled(list)));
        &&& prefix(list) is None
        &&& own_name(spelled(list)) is None
        &&& told_of(of, Root::Udm, list, true)
        &&& forall|i: int|
            0 <= i < items.len() ==> fair(
                typed_after(from, list),
                #[trigger] items[i],
                under.skip(k + 1),
            )
    }
}

/// What such a comparison needs: a search that is not one of groups, over events, whose
/// bare fields the row has; no total at a side; and an event that has each of the word's
/// fields as the schema says ([`field_ready`]).
pub(super) open spec fn word_ready(l: Lowering, ctx: Ctx, q: Asked, part: Part) -> bool {
    part.is matches Kind::Compare(left, _, right, _) && {
        &&& !q.totals.dom().contains(left.at) && !q.totals.dom().contains(right.at)
        &&& bare_ready(l, ctx) && bare_here(ctx, q)
        &&& left.is matches Kind::Word(name) && (grouped_names(name@) matches Some(names)
            ==> forall|k: int| 0 <= k < names.len() ==> field_ready(q, #[trigger] names[k]))
    }
}

/// Whether the row has the fields that stand without a variable, of an event.
pub(super) open spec fn bare_ready(l: Lowering, ctx: Ctx) -> bool {
    &&& l.search && !(ctx is Grouped)
    &&& input_of(l, Seq::empty()) matches Some(i) && here(ctx, i) && l.inputs@[i].source is Events
}

/// Whether the event of those fields is there, where the row may have no columns of it.
pub(super) open spec fn bare_here(ctx: Ctx, q: Asked) -> bool {
    ctx is Where || ctx is Above ==> seen(q, Seq::empty()).there
}

/// The fields and the text of a grouped field beside a text that is not empty.
pub(super) open spec fn word_asked(left: Part, right: Part) -> Option<(Seq<Text>, Text)> {
    match (left.is, text_written(right)) {
        (Kind::Word(name), Some(text)) => if text.len() > 0 && grouped_names(name@) is Some {
            Some((grouped_names(name@)->0, text))
        } else {
            None
        },
        _ => None,
    }
}

/// Whether a test holds where one of some fields has a text, or where none has.
pub(super) open spec fn tells_word(
    was: Lowering,
    is: Lowering,
    r: Predicate,
    ctx: Ctx,
    names: Seq<Text>,
    text: Text,
    equals: bool,
    nocase: bool,
) -> bool {
    forall|q: Asked, w: World, s: Scope|
        #![trigger fits(is, ctx, q, w, s), grouped_holds(q, names, Value::Str(text), false, letter_case(q, nocase))]
        fits(is, ctx, q, w, s) && bare_ready(was, ctx) && bare_here(ctx, q) && (forall|k: int|
            0 <= k < names.len() ==> field_ready(q, #[trigger] names[k])) ==> true_when(
            w,
            r,
            s,
            grouped_holds(q, names, Value::Str(text), false, letter_case(q, nocase)) == equals,
        )
}

/// It is as ready in a lowering that has grown.
pub(super) proof fn lemma_same_word(was: Lowering, is: Lowering, ctx: Ctx, q: Asked, part: Part)
    requires
        grows(was, is),
    ensures
        word_ready(is, ctx, q, part) == word_ready(was, ctx, q, part),
        bare_ready(is, ctx) == bare_ready(was, ctx),
{
    assert forall|i: int| 0 <= i < was.inputs@.len() implies (#[trigger] is.inputs@[i]).var
        == was.inputs@[i].var && is.inputs@[i].source == was.inputs@[i].source by {
        assert(input_grows(was.inputs@[i], is.inputs@[i]));
    }
    lemma_same_input(was.inputs@, is.inputs@, Seq::empty(), 0);
    lemma_input_there(was, Seq::empty(), 0);
}

/// An input that is found is one of them.
proof fn lemma_input_there(l: Lowering, name: Text, from: int)
    ensures
        super::fits::input_from(l.inputs@, name, from) matches Some(i) ==> 0 <= i < l.inputs@.len()
            && l.inputs@[i].var@ == name,
    decreases l.inputs@.len() - from,
{
    if 0 <= from < l.inputs@.len() {
        lemma_input_there(l, name, from + 1);
    }
}

/// Whether one of a field's values in the event is a text.
pub(super) open spec fn field_hit(q: Asked, name: Text, text: Text, nocase: bool) -> bool {
    hit(q, start(Root::Udm), record(seen(q, Seq::empty())), name_steps(name), text, nocase)
}

/// What the meaning says of one field is that.
proof fn lemma_field_hit(q: Asked, name: Text, text: Text, nocase: bool)
    requires
        field_ready(q, name),
    ensures
        field_hit(q, name, text, nocase) == some_hit(
            grouped_list(q, name),
            |v: Value| equal(v, Value::Str(text), letter_case(q, nocase)),
        ),
{
    let of = seen(q, Seq::empty());
    let (from, under) = (start(Root::Udm), name_steps(name));
    let typed = typed_after(from, under);
    let k = first_from(from, under, 0);
    lemma_first_from(from, under, 0);
    lemma_names(name);
    let found = reached(from, record(of), Seq::empty(), under);
    lemma_spelled_all(under);
    if k >= under.len() {
        lemma_not_empty(under);
        lemma_hit_one(q, from, record(of), under, text, nocase);
        assert(single(found[0]));
    } else {
        lemma_spelled_all(under.take(k + 1));
        lemma_not_empty(under.take(k + 1));
        lemma_singles_through(from, record(of), under, k);
    }
    let is_it = |v: Value| equal(v, Value::Str(text), letter_case(q, nocase));
    let lists = Seq::new(found.len(), |i: int| listed(or_zero(q, typed, found[i])));
    let hold = super::nested::is_the_text(q, typed, text, nocase);
    lemma_flat_hit(lists, is_it);
    assert forall|i: int| 0 <= i < found.len() implies some_hit(#[trigger] lists[i], is_it) == hold(
        found[i],
    ) by {
        let v = or_zero(q, typed, found[i]);
        assert(single(found[i]));
        lemma_listed_single(v);
        assert(is_it(lists[i][0]) == hold(found[i]));
    }
    if some_hit(found, hold) {
        let i = choose|i: int| 0 <= i < found.len() && hold(#[trigger] found[i]);
        assert(some_hit(lists[i], is_it));
    }
    if some_hit(lists.flatten(), is_it) {
        let i = choose|i: int| 0 <= i < lists.len() && some_hit(#[trigger] lists[i], is_it);
        assert(hold(found[i]));
    }
}

/// The list of one value has that value alone.
proof fn lemma_listed_single(v: Value)
    requires
        single(v),
        !(v is Missing),
    ensures
        listed(v).len() == 1,
        one(listed(v)[0]) == one(v),
{
    if let Value::List(items) = v {
        if items.len() != 1 {
            assert(one(v) == v);
        }
    }
}

/// A name's steps are names.
proof fn lemma_names(name: Text)
    ensures
        names_only(name_steps(name)),
{
}

/// The text of names is that of them behind nothing.
proof fn lemma_spelled_all(under: Seq<Step>)
    ensures
        dotted_all(Seq::empty(), under) == spelled(under),
{
    lemma_dotted_all(Seq::empty(), under);
    assert(spelled(Seq::<Step>::empty()) == Seq::<char>::empty());
    assert(Seq::<Step>::empty() + under =~= under);
}

/// The first steps of a walked path of names are those that its first names walk.
proof fn lemma_walked_take(root: Root, raw: Seq<Raw>, n: int)
    requires
        0 <= n <= raw.len(),
        names_only(raw.map_values(|step: Raw| step_of(step))),
    ensures
        walked(root, raw).steps.len() == raw.len(),
        walked(root, raw.take(n)).steps == walked(root, raw).steps.take(n),
    decreases raw.len(),
{
    if raw.len() == 0 {
        assert(raw.take(n) =~= raw);
        assert(walked(root, raw).steps.take(n) =~= walked(root, raw).steps);
    } else {
        let before = raw.drop_last();
        let names = before.map_values(|step: Raw| step_of(step));
        assert forall|k: int| 0 <= k < names.len() implies (#[trigger] names[k]) is Name by {
            assert(raw.map_values(|step: Raw| step_of(step))[k] is Name);
        }
        assert(raw.map_values(|step: Raw| step_of(step))[raw.len() - 1] is Name);
        assert(raw.last() is Name);
        assert(walked(root, raw) == walk_step(walked(root, before), raw.last()));
        if n == raw.len() {
            lemma_walked_take(root, before, n - 1);
            assert(raw.take(n) =~= raw);
            assert(walked(root, raw).steps.take(n) =~= walked(root, raw).steps);
        } else {
            lemma_walked_take(root, before, n);
            assert(before.take(n) =~= raw.take(n));
            assert(walked(root, before).steps.take(n) =~= walked(root, raw).steps.take(n));
        }
    }
}

/// The typed steps of names are those names.
proof fn lemma_tracks(steps: Seq<fields::Step>, raw: Seq<Raw>, under: Seq<Step>)
    requires
        all_said(steps) == walked(Root::Udm, raw).steps,
        under == raw.map_values(|step: Raw| step_of(step)),
        names_only(under),
    ensures
        tracks(steps, start(Root::Udm), under),
{
    lemma_walked_take(Root::Udm, raw, raw.len() as int);
    assert(steps.len() == all_said(steps).len());
    assert forall|k: int| 0 <= k < steps.len() implies (
    #[trigger] steps[k] matches fields::Step::Field { name, repeated } && under[k] == Step::Name(
        name@,
    ) && repeated == repeated_at(start(Root::Udm), under, k)) by {
        assert(names_only(under.take(k + 1))) by {
            assert forall|j: int| 0 <= j < k + 1 implies (#[trigger] under.take(
                k + 1,
            )[j]) is Name by {
                assert(under[j] is Name);
            }
        }
        lemma_walked_repeats(Root::Udm, raw, k);
        assert(all_said(steps)[k] == said(steps[k]));
        lemma_walked_take(Root::Udm, raw, k + 1);
        assert(walked(Root::Udm, raw.take(k + 1)).steps.last() == walked(Root::Udm, raw).steps[k]);
        assert(raw.take(k + 1).last() == raw[k]);
        assert(under[k] is Name);
        assert(raw[k] is Name);
    }
}

/// What a column of one field that has no list is worth is what the field has.
#[verifier::spinoff_prover]
proof fn lemma_one_value(q: Asked, path: WrittenPath, name: Text, text: Text, nocase: bool)
    requires
        field_ready(q, name),
        steps_of(path) == name_steps(name),
        path.of@.len() == 0,
        first_from(start(Root::Udm), name_steps(name), 0) >= name_steps(name).len(),
        seen(q, Seq::empty()).from is Events,
    ensures
        single(field_value(q, path)),
        equal(field_value(q, path), Value::Str(text), letter_case(q, nocase)) == field_hit(
            q,
            name,
            text,
            nocase,
        ),
{
    let of = seen(q, Seq::empty());
    let (from, under) = (start(Root::Udm), name_steps(name));
    assert(path.of@ =~= Seq::<char>::empty());
    lemma_names(name);
    lemma_first_from(from, under, 0);
    lemma_spelled_all(under);
    lemma_not_empty(under);
    lemma_hit_one(q, from, record(of), under, text, nocase);
    assert(!super::own::last_repeated(from, under));
    lemma_value_told(q, of, Root::Udm, under, false);
    assert(field_value(q, path) == value_under(q, of, Root::Udm, under));
}

/// What the column of the outermost list of one field is worth is its elements.
#[verifier::spinoff_prover]
proof fn lemma_outer_list(q: Asked, path: WrittenPath, name: Text)
    requires
        field_ready(q, name),
        first_from(start(Root::Udm), name_steps(name), 0) < name_steps(name).len(),
        steps_of(path) == name_steps(name).take(
            first_from(start(Root::Udm), name_steps(name), 0) + 1,
        ),
        path.of@.len() == 0,
        seen(q, Seq::empty()).from is Events,
    ensures
        ({
            let under = name_steps(name);
            let list = under.take(first_from(start(Root::Udm), under, 0) + 1);
            let items = elements(
                looked(record(seen(q, Seq::empty())), dotted_all(Seq::empty(), list)),
            );
            &&& whole(q, path) == items
            &&& listed(listing(items)) == items
            &&& !(listing(items) is Missing)
            &&& items == elements(column(Value::Map(seen(q, Seq::empty()).event), spelled(list)))
        }),
{
    let of = seen(q, Seq::empty());
    let (from, under) = (start(Root::Udm), name_steps(name));
    let k = first_from(from, under, 0);
    let list = under.take(k + 1);
    assert(path.of@ =~= Seq::<char>::empty());
    lemma_names(name);
    lemma_first_from(from, under, 0);
    lemma_spelled_all(list);
    lemma_not_empty(list);
    assert(list.take(k) =~= under.take(k));
    assert(repeated_at(from, list, k));
    lemma_list_reached(q, of, Root::Udm, list);
    let items = elements(column(Value::Map(of.event), spelled(list)));
    assert(are_items(items));
    lemma_items(items);
}

/// A test of a word holds as the meaning says, where that of each of its fields does.
proof fn lemma_grouped(q: Asked, names: Seq<Text>, text: Text, nocase: bool)
    requires
        forall|k: int| 0 <= k < names.len() ==> field_ready(q, #[trigger] names[k]),
    ensures
        grouped_holds(q, names, Value::Str(text), false, letter_case(q, nocase)) == exists|k: int|
            0 <= k < names.len() && field_hit(q, #[trigger] names[k], text, nocase),
{
    let case = letter_case(q, nocase);
    let is_it = |v: Value| equal(v, Value::Str(text), case);
    assert forall|k: int| 0 <= k < names.len() implies field_hit(
        q,
        #[trigger] names[k],
        text,
        nocase,
    ) == some_hit(grouped_list(q, names[k]), is_it) by {
        lemma_field_hit(q, names[k], text, nocase);
    }
    if exists|k: int| 0 <= k < names.len() && field_hit(q, #[trigger] names[k], text, nocase) {
        let k = choose|k: int|
            0 <= k < names.len() && field_hit(q, #[trigger] names[k], text, nocase);
        let xs = grouped_list(q, names[k]);
        let j = choose|j: int| 0 <= j < xs.len() && is_it(#[trigger] xs[j]);
        assert(equal(grouped_list(q, names[k])[j], Value::Str(text), case));
    }
    if grouped_holds(q, names, Value::Str(text), false, case) {
        let (k, j) = choose|k: int, j: int|
            0 <= k < names.len() && 0 <= j < grouped_list(q, names[k]).len() && equal(
                #[trigger] grouped_list(q, names[k])[j],
                Value::Str(text),
                case,
            );
        assert(is_it(grouped_list(q, names[k])[j]));
        assert(field_hit(q, names[k], text, nocase));
    }
}

/// One name more is one step more.
proof fn lemma_one_name(raw: Seq<Raw>, one: Raw, parts: Seq<Text>, part: Text)
    requires
        raw.map_values(|step: Raw| step_of(step)) == parts.map_values(
            |part: Text| Step::Name(part),
        ),
        step_of(one) == Step::Name(part),
    ensures
        raw.push(one).map_values(|step: Raw| step_of(step)) == parts.push(part).map_values(
            |part: Text| Step::Name(part),
        ),
{
    let (steps, names) = (
        raw.map_values(|step: Raw| step_of(step)),
        parts.map_values(|part: Text| Step::Name(part)),
    );
    assert(raw.push(one).map_values(|step: Raw| step_of(step)) =~= steps.push(step_of(one)));
    assert(parts.push(part).map_values(|part: Text| Step::Name(part)) =~= names.push(
        Step::Name(part),
    ));
}

/// The texts of some names.
pub(super) open spec fn texts_of(names: Seq<&str>) -> Seq<Text> {
    names.map_values(|name: &str| name@)
}

} // verus!

/// The names between the dots of a name.
#[verus_spec(r =>
    ensures
        r@.map_values(|step: Raw| step_of(step)) == name_steps(name@),
)]
fn names_in(name: &str) -> Vec<Raw> {
    let mut out: Vec<Raw> = Vec::new();
    let mut now = String::new();
    proof_decl! {
        let ghost dot = seq!['.'];
        let ghost mut start = 0int;
        let ghost mut done = Seq::<Text>::empty();
    }
    proof! {
        assert(name@.skip(0) =~= name@);
        assert(done + split(name@, dot) =~= split(name@, dot));
        assert(out@.map_values(|step: Raw| step_of(step)) =~= done.map_values(|part: Text| Step::Name(part)));
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(iter =>
        invariant
            iter.seq() == name@,
            dot == seq!['.'],
            0 <= start <= iter.index(),
            now@ == name@.subrange(start, iter.index() as int),
            forall|j: int| start <= j < iter.index() ==> name@[j] != '.',
            split(name@, dot) == done + split(name@.skip(start), dot),
            out@.map_values(|step: Raw| step_of(step)) == done.map_values(|part: Text| Step::Name(part)),
    ))]
    for c in name.chars() {
        proof_decl! { let ghost (n, before) = (iter.index() as int, out@); }
        if c == '.' {
            proof! {
                let rest = name@.skip(start);
                lemma_find(rest, '.', 0);
                assert(rest[n - start] == '.');
                assert(rest.take(n - start) =~= now@);
                assert(rest.skip(n - start + 1) =~= name@.skip(n + 1));
                assert(split(rest, dot) == seq![now@] + split(name@.skip(n + 1), dot));
                assert(done + split(rest, dot) =~= done.push(now@) + split(name@.skip(n + 1), dot));
                let so_far = done;
                done = done.push(now@);
                assert(done.drop_last() =~= so_far);
                start = n + 1;
            }
            out.push(Raw::Name(now));
            proof! { lemma_one_name(before, out@.last(), done.drop_last(), done.last()); }
            now = String::new();
            proof! {
                assert(done.drop_last().push(done.last()) =~= done);
                assert(before.push(out@.last()) =~= out@);
                assert(out@.map_values(|step: Raw| step_of(step)) =~= done.map_values(|part: Text| Step::Name(part)));
                assert(now@ =~= name@.subrange(start, n + 1));
            }
        } else {
            now.push(c);
            proof! { assert(now@ =~= name@.subrange(start, n + 1)); }
        }
    }
    proof! {
        let rest = name@.skip(start);
        lemma_find(rest, '.', 0);
        assert(now@ =~= rest);
        assert(split(rest, dot) =~= seq![rest]);
        let so_far = done;
        done = done.push(now@);
        assert(done.drop_last() =~= so_far);
    }
    proof_decl! { let ghost before = out@; }
    out.push(Raw::Name(now));
    proof! {
        lemma_one_name(before, out@.last(), done.drop_last(), done.last());
        assert(done.drop_last().push(done.last()) =~= done);
        assert(before.push(out@.last()) =~= out@);
        assert(done =~= split(name@, dot));
        assert(out@.map_values(|step: Raw| step_of(step)) =~= done.map_values(|part: Text| Step::Name(part)));
        assert(out@.map_values(|step: Raw| step_of(step)) =~= name_steps(name@));
    }
    out
}

/// What a grouped field is compared with, other than a text.
#[verus_verify]
enum Among<'a> {
    /// A regular expression, and whether `nocase` is written.
    Pattern(&'a String, bool),
    /// The rows of a list or of a table, how it compares, and whether `nocase` is written.
    Rows(Within, &'a Part, bool),
}

#[verus_verify]
impl Lowering<'_, '_> {
    /// A grouped field of Search (`ip = "1.2.3.4"`): any of its fields. Only
    /// `=` and `!=` with a text that is not empty, the group on the left.
    #[verus_spec(r =>
        ensures
            grows(*old(self), *final(self)),
            r is None ==> *final(self) == *old(self),
            word_asked(*left, *right) matches Some((names, text)) ==> op is Eq || op is Ne ==> {
                &&& r is None ==> !bare_ready(*old(self), ctx)
                &&& r is Some ==> tells_word(*old(self), *final(self), r->0, ctx, names, text, op is Eq, nocase)
            },
    )]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(clippy::too_many_lines, reason = "one loop, with its invariants")
    )]
    pub(super) fn grouped(
        &mut self,
        left: &Part,
        right: &Part,
        op: Compare,
        nocase: bool,
        ctx: Ctx,
        at: ByteSpan,
    ) -> Option<Predicate> {
        proof! {
            lemma_still(*self);
            reveal_strlit("");
            assert(""@ =~= Seq::<char>::empty());
        }
        if matches!(ctx, Ctx::Grouped) {
            return None;
        }
        let Kind::Word(name) = &left.is else {
            return None;
        };
        let fields = grouped_fields(name)?;
        // What an empty text finds in a group is on no page, so it is compared
        // as any word that stands alone is: with a box.
        let value = string_of(right)?;
        if value.is_empty() {
            return None;
        }
        let negated = match op {
            Compare::Eq => false,
            Compare::Ne => true,
            _ => return None,
        };
        let input = self.input_named("")?;
        let place = self.session.place(at);
        let mut tests: Vec<Predicate> = Vec::new();
        let mut i = 0;
        proof_decl! { let ghost names = texts_of(fields@); }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= fields@.len(),
                names == texts_of(fields@),
                tests@.len() == i,
                input_of(*old(self), Seq::empty()) == Some(input as int),
                input < old(self).inputs@.len(),
                grows(*old(self), *self),
                forall|q: Asked, w: World, s: Scope, k: int|
                    #![trigger fits(*self, ctx, q, w, s), field_hit(q, names[k], value@, nocase)]
                    fits(*self, ctx, q, w, s) && bare_ready(*old(self), ctx) && bare_here(ctx, q) && 0 <= k < i && field_ready(q, names[k])
                        ==> true_when(w, tests@[k], s, field_hit(q, names[k], value@, nocase)),
            decreases fields@.len() - i,
        ))]
        while i < fields.len() {
            proof_decl! { let ghost (before, made) = (*self, tests@); }
            let one = self.in_field(input, fields[i], value.as_str(), nocase, ctx, at);
            proof! {
                lemma_same_word(*old(self), before, ctx, arbitrary(), *left);
                super::boxes::lemma_grows_on(*old(self), before, *self);
                assert forall|i: int| 0 <= i < old(self).inputs@.len() implies (#[trigger] before.inputs@[i]).var
                    == old(self).inputs@[i].var by {
                    assert(input_grows(old(self).inputs@[i], before.inputs@[i]));
                }
                lemma_same_input(old(self).inputs@, before.inputs@, Seq::empty(), 0);
            }
            tests.push(one);
            proof! {
                assert forall|q: Asked, w: World, s: Scope, k: int|
                    #![trigger fits(*self, ctx, q, w, s), field_hit(q, names[k], value@, nocase)]
                    fits(*self, ctx, q, w, s) && bare_ready(*old(self), ctx) && bare_here(ctx, q) && 0 <= k < i + 1 && field_ready(q, names[k])
                        implies true_when(w, tests@[k], s, field_hit(q, names[k], value@, nocase)) by {
                    if k < i {
                        lemma_fits_fewer(before, *self, ctx, q, w, s);
                        assert(tests@[k] == made[k]);
                        assert(true_when(w, made[k], s, field_hit(q, names[k], value@, nocase)));
                    } else {
                        assert(names[k] == fields@[k]@);
                    }
                }
            }
            i += 1;
        }
        proof_decl! { let ghost all = tests@; }
        let any = Predicate::some_of(tests);
        proof_decl! { let ghost bare = any; }
        proof! {
            assert forall|q: Asked, w: World, s: Scope|
                #![trigger fits(*self, ctx, q, w, s), grouped_holds(q, names, Value::Str(value@), false, letter_case(q, nocase))]
                fits(*self, ctx, q, w, s) && bare_ready(*old(self), ctx) && bare_here(ctx, q) && (forall|k: int|
                    0 <= k < names.len() ==> field_ready(q, #[trigger] names[k]))
                    implies true_when(w, bare, s, grouped_holds(q, names, Value::Str(value@), false, letter_case(q, nocase))) by {
                lemma_grouped(q, names, value@, nocase);
                let hold = Seq::new(names.len(), |k: int| field_hit(q, names[k], value@, nocase));
                let so = grouped_holds(q, names, Value::Str(value@), false, letter_case(q, nocase));
                assert(so == exists|k: int| 0 <= k < hold.len() && hold[k]) by {
                    if so {
                        let k = choose|k: int| 0 <= k < names.len() && field_hit(q, #[trigger] names[k], value@, nocase);
                        assert(hold[k]);
                    }
                    if exists|k: int| 0 <= k < hold.len() && hold[k] {
                        let k = choose|k: int| 0 <= k < hold.len() && hold[k];
                        assert(field_hit(q, names[k], value@, nocase));
                    }
                }
                assert forall|p: means::Predicate| #[trigger] says(bare.formal(), p) implies tells(w, p, s, so) by {
                    let ps = p->Any_0;
                    assert forall|k: int| 0 <= k < ps.len() implies tells(w, #[trigger] ps[k], s, hold[k]) by {
                        assert(true_when(w, all[k], s, field_hit(q, names[k], value@, nocase)));
                        assert(says(all[k].formal(), ps[k]));
                    }
                    lemma_any_tells(w, ps, s, hold);
                }
            }
        }
        if !negated {
            return Some(any);
        }
        let any = any.at(place, &[]);
        proof_decl! { let ghost placed = any; }
        let settled = Predicate::settle(any);
        proof_decl! { let ghost first = settled; }
        let settled = settled.at(place, &[]);
        proof_decl! { let ghost inner = settled; }
        let r = Predicate::not(settled);
        proof! {
            assert forall|q: Asked, w: World, s: Scope|
                #![trigger fits(*self, ctx, q, w, s), grouped_holds(q, names, Value::Str(value@), false, letter_case(q, nocase))]
                fits(*self, ctx, q, w, s) && bare_ready(*old(self), ctx) && bare_here(ctx, q) && (forall|k: int|
                    0 <= k < names.len() ==> field_ready(q, #[trigger] names[k]))
                    implies true_when(w, r, s, !grouped_holds(q, names, Value::Str(value@), false, letter_case(q, nocase))) by {
                let so = grouped_holds(q, names, Value::Str(value@), false, letter_case(q, nocase));
                assert(true_when(w, bare, s, so));
                lemma_placed_true(w, placed, bare, s, so);
                lemma_denied(w, r, inner, first, placed, s, so);
            }
        }
        Some(r)
    }

    /// Whether a part is a word of a search that stands for several fields.
    #[verus_spec(r =>
        ensures
            r ==> self.search && (part.is matches Kind::Word(name) && grouped_names(name@) is Some),
    )]
    pub(super) fn is_grouped_word(&self, part: &Part) -> bool {
        match &part.is {
            Kind::Word(name) => self.search && fields_of(name.as_str()).is_some(),
            _ => false,
        }
    }

    /// A grouped field of Search beside a regular expression or in a list: some value of
    /// some of its fields. "You can match a grouped field using a regular expression and
    /// using the nocase operator. Reference lists are also supported" (search syntax).
    // unproved(pending #5246): what a grouped field matches among a pattern or a list is not written
    #[verus_verify(external_body)]
    pub(super) fn word_among(&mut self, expr: &Part, ctx: Ctx) -> Predicate {
        let at = expr.at;
        let (side, sought, negated) = match &expr.is {
            Kind::Compare(left, sign, right, nocase) => {
                let ((Kind::Word(side), Kind::Regex(pattern))
                | (Kind::Regex(pattern), Kind::Word(side))) = (&left.is, &right.is)
                else {
                    return self.boxed_truth(expr, ctx);
                };
                let negated = match Compare::read(*sign) {
                    Compare::Eq => false,
                    Compare::Ne => true,
                    _ => return self.boxed_truth(expr, ctx),
                };
                (side, Among::Pattern(pattern, *nocase), negated)
            }
            Kind::In(left, within, right, nocase)
                if matches!(right.is, Kind::List(_) | Kind::Column(..)) =>
            {
                let Kind::Word(name) = &left.is else {
                    return self.boxed_truth(expr, ctx);
                };
                (name, Among::Rows(*within, right, *nocase), false)
            }
            _ => return self.boxed_truth(expr, ctx),
        };
        let (Some(fields), Some(input), false) = (
            grouped_fields(side),
            self.input_named(""),
            matches!(ctx, Ctx::Grouped),
        ) else {
            return self.boxed_truth(expr, ctx);
        };
        let place = self.session.place(at);
        let tests = fields
            .into_iter()
            .map(|name| self.field_among(input, name, &sought, ctx, at))
            .collect();
        let any = Predicate::some_of(tests);
        if negated {
            let settled = Predicate::settle(any.at(place, &[]));
            Predicate::not(settled.at(place, &[]))
        } else {
            any
        }
    }

    /// The test of one field of [`Lowering::word_among`].
    // unproved(pending #5246): what a grouped field matches among a pattern or a list is not written
    #[verus_verify(external_body)]
    fn field_among(
        &mut self,
        input: usize,
        name: &str,
        sought: &Among<'_>,
        ctx: Ctx,
        at: ByteSpan,
    ) -> Predicate {
        let place = self.session.place(at);
        let mut raw = names_in(name);
        let path = fields::walk(fields::Root::Event, raw.as_slice());
        let k = fields::first_list(path.steps.as_slice());
        if k < path.steps.len() {
            raw.truncate(k + 1);
            if let Some(column) = self.inputs[input].outer(&path, place) {
                let list = self.named(input, column.as_str(), ctx);
                let list = list.at(place, self.session.via());
                let body = self.under_among("$m1", 1, &path.steps[k + 1..], &path, sought, at);
                return Predicate::some(list, "$m1", body).at(place, &[]);
            }
        }
        let value = self.column(input, &path, false, at, ctx);
        self.is_among(value, sought, at)
    }

    /// The same of what the steps lead to from an element of a list.
    // unproved(pending #5246): what a grouped field matches among a pattern or a list is not written
    #[verus_verify(external_body)]
    fn under_among(
        &self,
        name: &str,
        n: usize,
        steps: &[fields::Step],
        path: &fields::Path,
        sought: &Among<'_>,
        at: ByteSpan,
    ) -> Predicate {
        let place = self.session.place(at);
        let element = Term::element(name);
        let k = fields::first_list(steps);
        if k >= steps.len() {
            let read = fields::steps_into(element.at(place, &[]), steps, path.timed, place);
            let zero = if steps.is_empty() {
                None
            } else {
                path.zero.term(self.profile)
            };
            let value = match zero {
                Some(zero) => super::coded::or_else(read, zero).at(place, &[]),
                None => read,
            };
            return self.is_among(value, sought, at);
        }
        let list = fields::or_empty(
            fields::steps_into(element, &steps[..=k], false, place),
            place,
        );
        let inner = format!("$m{}", n + 1);
        let body = self.under_among(&inner, n + 1, &steps[k + 1..], path, sought, at);
        Predicate::some(list, &inner, body).at(place, &[])
    }

    /// Whether one value has the pattern or is in the list.
    // unproved(pending #5246): what a grouped field matches among a pattern or a list is not written
    #[verus_verify(external_body)]
    fn is_among(&self, value: Term, sought: &Among<'_>, at: ByteSpan) -> Predicate {
        match sought {
            Among::Pattern(pattern, nocase) => {
                let case = self.case_of(*nocase, Some(pattern));
                self.pattern(value, std::slice::from_ref(*pattern), case, at, false)
            }
            Among::Rows(within, rows, nocase) => self.among_rows(value, *within, rows, *nocase, at),
        }
    }

    /// The test of one field of a word: of its value, or over its lists.
    #[verus_spec(r =>
        requires
            input < old(self).inputs@.len(),
        ensures
            grows(*old(self), *final(self)),
            forall|q: Asked, w: World, s: Scope|
                #![trigger fits(*final(self), ctx, q, w, s), field_hit(q, name@, text@, nocase)]
                fits(*final(self), ctx, q, w, s) && bare_ready(*old(self), ctx) && bare_here(ctx, q) && input_of(*old(self), Seq::empty())
                    == Some(input as int) && field_ready(q, name@) ==> true_when(w, r, s, field_hit(q, name@, text@, nocase)),
    )]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(clippy::too_many_lines, reason = "a value or a list, with its proof")
    )]
    fn in_field(
        &mut self,
        input: usize,
        name: &str,
        text: &str,
        nocase: bool,
        ctx: Ctx,
        at: ByteSpan,
    ) -> Predicate {
        let place = self.session.place(at);
        let mut raw = names_in(name);
        let path = fields::walk(fields::Root::Event, raw.as_slice());
        proof_decl! {
            let ghost was = *self;
            let ghost steps = all_said(path.steps@);
            let ghost named = raw@;
            let ghost under = name_steps(name@);
            let ghost from = start(Root::Udm);
        }
        proof! {
            lemma_names(name@);
            lemma_tracks(path.steps@, raw@, under);
        }
        let k = fields::first_list(path.steps.as_slice());
        proof! {
            assert forall|j: int| 0 <= j < k implies !#[trigger] repeated_at(from, under, j) by {
                assert(!fields::is_a_list(path.steps@[j]));
            }
            if k < under.len() {
                assert(fields::is_a_list(path.steps@[k as int]));
            }
            lemma_is_first(from, under, k as int);
        }
        if k < path.steps.len() {
            // The steps down to the outermost list, whose column it is.
            raw.truncate(k + 1);
            if let Some(column) = self.inputs[input].outer(&path, place) {
                proof! {
                    assert(self.inputs@ =~= was.inputs@.update(input as int, self.inputs@[input as int]));
                    lemma_one_grew(was, *self, input as int);
                }
                let made = self.named(input, column.as_str(), ctx);
                proof_decl! { let ghost bare = made; }
                let list = made.at(place, self.session.via());
                proof_decl! { let ghost outer = list; }
                proof! {
                    lemma_placed(list, made, read_term(*self, input as int, column@, ctx));
                    assert(input_grows(was.inputs@[input as int], self.inputs@[input as int]));
                    assert(read_term(*self, input as int, column@, ctx) == read_term(was, input as int, column@, ctx));
                }
                let behind = slice_subrange(path.steps.as_slice(), k + 1, path.steps.len());
                let sought = Sought {
                    text,
                    nocase,
                    zero: &path.zero,
                    timed: path.timed,
                    at: place,
                };
                let body = self.found_under("$m1", 1, behind, &sought);
                proof_decl! { let ghost test = body; }
                let made = Predicate::some(list, "$m1", body);
                proof_decl! { let ghost whole_test = made; }
                let r = made.at(place, &[]);
                proof! {
                    let of = WrittenPath { of: was.inputs@[input as int].var, steps: raw, known: true };
                    assert(raw@ =~= named.take(k + 1));
                    assert(steps_of(of) =~= under.take(k + 1));
                    lemma_walked_take(Root::Udm, named, k + 1);
                    assert forall|q: Asked, w: World, s: Scope|
                        #![trigger fits(*self, ctx, q, w, s), field_hit(q, name@, text@, nocase)]
                        fits(*self, ctx, q, w, s) && bare_ready(was, ctx) && bare_here(ctx, q) && input_of(was, Seq::empty())
                            == Some(input as int) && field_ready(q, name@) implies true_when(w, r, s, field_hit(q, name@, text@, nocase)) by {
                        let k = k as int;
                        let event = record(seen(q, Seq::empty()));
                        let list = under.take(k + 1);
                        let items = elements(looked(event, dotted_all(Seq::empty(), list)));
                        let next = typed_after(from, list);
                        let rest = under.skip(k + 1);
                        lemma_input_there(was, Seq::empty(), 0);
                        lemma_first_text(steps.take(k + 1), Root::Udm, raw@);
                        assert(located(was, of) == Some((input as int, steps.take(k + 1))));
                        assert(self.inputs@[input as int].source == was.inputs@[input as int].source);
                        assert(super::fits::comes_from(self.inputs@[input as int].source, seen(q, self.inputs@[input as int].var@).from));
                        assert(self.inputs@[input as int].var@ =~= Seq::<char>::empty());
                        assert(reads_column(was, of, true, ctx, q));
                        assert(super::spelled::ends_repeated(steps.take(k + 1))) by {
                            assert(steps[k] == said(path.steps@[k]));
                            assert(fields::is_a_list(path.steps@[k]));
                        }
                        lemma_path_worth(was, *self, of, input as int, steps.take(k + 1), true, ctx, q, w, s, outer);
                        lemma_outer_list(q, of, name@);
                        lemma_type_on(from, under, k + 1);
                        lemma_tracks_on(path.steps@, from, under, k + 1);
                        lemma_hit_through(q, from, event, under, k, text@, nocase);
                        let hold = hit_at(q, next, rest, text@, nocase);
                        assert forall|i: int, here: Scope| 0 <= i < items.len() && alike(here, s) implies true_when(
                            w, test, #[trigger] here.element(i as nat, "$m1"@, items[i]), hold(items[i])) by {
                            let there = here.element(i as nat, "$m1"@, items[i]);
                            assert(there.elements.contains_pair("$m1"@, items[i]));
                            assert(fair(next, items[i], rest));
                            assert(true_when(w, test, there, hit(q, next, items[i], rest, sought.text@, sought.nocase)));
                        }
                        lemma_some_worth(w, whole_test, outer, "$m1"@, test, s, listing(items), items, hold);
                        lemma_placed_true(w, r, whole_test, s, some_hit(items, hold));
                    }
                }
                return r;
            }
        }
        let column = self.column(input, &path, false, at, ctx);
        proof_decl! { let ghost read = column; }
        let r = self.is_text(column, text, nocase, place);
        proof! {
            let of = WrittenPath { of: was.inputs@[input as int].var, steps: raw, known: true };
            assert forall|q: Asked, w: World, s: Scope|
                #![trigger fits(*self, ctx, q, w, s), field_hit(q, name@, text@, nocase)]
                fits(*self, ctx, q, w, s) && bare_ready(was, ctx) && bare_here(ctx, q) && input_of(was, Seq::empty())
                    == Some(input as int) && field_ready(q, name@) implies true_when(w, r, s, field_hit(q, name@, text@, nocase)) by {
                assert(k == under.len());
                lemma_input_there(was, Seq::empty(), 0);
                lemma_first_text(steps, Root::Udm, raw@);
                assert(steps_of(of) =~= under);
                assert(located(was, of) == Some((input as int, steps)));
                assert(input_grows(was.inputs@[input as int], self.inputs@[input as int]));
                assert(super::fits::comes_from(self.inputs@[input as int].source, seen(q, self.inputs@[input as int].var@).from));
                assert(self.inputs@[input as int].var@ =~= Seq::<char>::empty());
                assert(reads_column(was, of, false, ctx, q));
                lemma_path_worth(was, *self, of, input as int, steps, false, ctx, q, w, s, read);
                lemma_one_value(q, of, name@, text@, nocase);
                assert(worth(w, read, s, field_value(q, of)));
            }
        }
        r
    }
}

verus! {

/// The text of a walked path of names is that of the names.
proof fn lemma_first_text(steps: Seq<Said>, root: Root, raw: Seq<Raw>)
    requires
        steps == walked(root, raw).steps,
    ensures
        written_as(steps) == spelled(raw.map_values(|step: Raw| step_of(step))),
{
    super::own::lemma_first_steps(root, raw, raw.len() as int);
    assert(steps.take(raw.len() as int) =~= steps);
    assert(raw.map_values(|step: Raw| step_of(step)).take(raw.len() as int) =~= raw.map_values(
        |step: Raw| step_of(step),
    ));
}

/// The denial of a settled test holds where the test does not.
proof fn lemma_denied(
    w: World,
    r: Predicate,
    inner: Predicate,
    first: Predicate,
    of: Predicate,
    s: Scope,
    so: bool,
)
    requires
        forall|p: means::Predicate| #[trigger]
            says(r.formal(), p) ==> (p matches means::Predicate::Not(x) && says(
                inner.formal(),
                *x,
            )),
        crate::made::dressed(inner.formal(), first.formal()),
        forall|p: means::Predicate| #[trigger]
            says(first.formal(), p) ==> (p matches means::Predicate::Settle(x) && says(
                of.formal(),
                *x,
            )),
        true_when(w, of, s, so),
    ensures
        true_when(w, r, s, !so),
{
    assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(
        w,
        p,
        s,
        !so,
    ) by {
        let x = *p->Not_0;
        lemma_dressed(inner.formal(), first.formal(), x);
        let y = *x->Settle_0;
        assert(tells(w, y, s, so));
        lemma_not_tells(w, y, s, so);
    }
}

} // verus!

/// The fields a grouped field of Search stands for, as the search syntax
/// reference lists them.
#[verus_spec(r =>
    ensures
        grouped_names(name@) matches Some(names) ==> (r matches Some(fields) && texts_of(fields@) == names),
)]
pub(super) fn grouped_fields(name: &str) -> Option<Vec<&'static str>> {
    match fields_of(name) {
        Some(fields) => Some(fields),
        None => fields_of(in_lower_case(name).as_str()),
    }
}

/// A word in lower case, as the table has it.
// unproved(library): it claims nothing, and the theorem is of the words that the table has
#[verus_verify(external_body)]
fn in_lower_case(name: &str) -> String {
    name.to_ascii_lowercase()
}

/// The same of a word in lower case.
#[verus_spec(r =>
    ensures
        match (r, grouped_names(name@)) {
            (Some(fields), Some(names)) => texts_of(fields@) == names,
            (None, None) => true,
            _ => false,
        },
)]
#[cfg_attr(
    not(verus_keep_ghost),
    expect(clippy::too_many_lines, reason = "one table")
)]
fn fields_of(name: &str) -> Option<Vec<&'static str>> {
    let fields = if name == "domain" {
        vec![
            "about.administrative_domain",
            "about.asset.network_domain",
            "network.dns.questions.name",
            "network.dns_domain",
            "principal.administrative_domain",
            "principal.asset.network_domain",
            "target.administrative_domain",
            "target.asset.hostname",
            "target.asset.network_domain",
            "target.hostname",
        ]
    } else if name == "email" {
        vec![
            "intermediary.user.email_addresses",
            "network.email.from",
            "network.email.to",
            "principal.user.email_addresses",
            "security_result.about.user.email_addresses",
            "target.user.email_addresses",
        ]
    } else if name == "file_path" {
        vec![
            "principal.file.full_path",
            "principal.process.file.full_path",
            "principal.process.parent_process.file.full_path",
            "target.file.full_path",
            "target.process.file.full_path",
            "target.process.parent_process.file.full_path",
        ]
    } else if name == "hash" {
        vec![
            "about.file.md5",
            "about.file.sha1",
            "about.file.sha256",
            "principal.process.file.md5",
            "principal.process.file.sha1",
            "principal.process.file.sha256",
            "security_result.about.file.sha256",
            "target.file.md5",
            "target.file.sha1",
            "target.file.sha256",
            "target.process.file.md5",
            "target.process.file.sha1",
            "target.process.file.sha256",
        ]
    } else if name == "hostname" {
        vec![
            "intermediary.hostname",
            "observer.hostname",
            "principal.asset.hostname",
            "principal.hostname",
            "src.asset.hostname",
            "src.hostname",
            "target.asset.hostname",
            "target.hostname",
        ]
    } else if name == "ip" {
        vec![
            "intermediary.ip",
            "observer.ip",
            "principal.artifact.ip",
            "principal.asset.ip",
            "principal.ip",
            "src.artifact.ip",
            "src.asset.ip",
            "src.ip",
            "target.artifact.ip",
            "target.asset.ip",
            "target.ip",
        ]
    } else if name == "namespace" {
        vec!["principal.namespace", "src.namespace", "target.namespace"]
    } else if name == "process_id" {
        vec![
            "principal.process.parent_process.pid",
            "principal.process.parent_process.product_specific_process_id",
            "principal.process.pid",
            "principal.process.product_specific_process_id",
            "target.process.parent_process.pid",
            "target.process.parent_process.product_specific_process_id",
            "target.process.pid",
            "target.process.product_specific_process_id",
        ]
    } else if name == "user" {
        vec![
            "about.user.userid",
            "observer.user.userid",
            "principal.user.user_display_name",
            "principal.user.userid",
            "principal.user.windows_sid",
            "src.user.userid",
            "target.user.user_display_name",
            "target.user.userid",
            "target.user.windows_sid",
        ]
    } else {
        return None;
    };
    proof! { assert(texts_of(fields@) =~= grouped_names(name@)->0); }
    Some(fields)
}
