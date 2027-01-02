//! What a column of an event is worth that is set before anything is unnested: the
//! value of the path it is named by, or the zero value of the path's type where the
//! event does not have it; of a repeated field that is read whole, its list.
//!
//! Ghost only: `fields::Input::read` makes the columns.

use opentide_semantics::env::Scope;
use opentide_semantics::meaning::World;
use opentide_semantics::value::{Text, Value, column, one};
use opentide_yaral::reading::Step as Raw;
use vstd::prelude::*;

use super::fields::{Source, Step as Typed, Zero};
use super::fits::{listing, own_root, own_under, value_under};
use super::meaning::asked::{Asked, Root, Seen, Step, Typing};
use super::meaning::fields::{
    dotted, elements, has_key, in_copy, list_at, looked, open_zero, or_zero, reached, read_at,
    record, start, step_of, stepped, takes_list, typed_after, unspecified, zero,
};
use super::spelled::unique::{lemma_spelled_unique, reader_name, reader_steps, spelled, then};
use super::spelled::{
    Said, all_said, ends_repeated, member, message_in, not_unnested, said, walk_step, walked,
    with_step, written_as,
};
use crate::form::Term;
use crate::told::worth;

verus! {

/// Whether a zero value is that of a type of the schema.
pub(super) open spec fn zero_is(zero: Zero, typing: Typing) -> bool {
    match typing {
        Typing::Text => zero is Text,
        Typing::Int => zero is Int,
        Typing::Real => zero is Real,
        Typing::Bool => zero is Bool,
        Typing::Enum(names) => if names.len() > 0 && unspecified(names[0]) {
            zero matches Zero::Enum(of) && of@.len() > 0 && of@[0]@ == names[0]
        } else {
            zero is EnumOpen
        },
        Typing::Message(_) => zero is Message,
        Typing::Unknown(name) => zero matches Zero::Open(own) && own@ == name,
    }
}

/// The value that a zero value is; none where it has no term.
pub(super) open spec fn zero_value(w: World, of: Zero) -> Value {
    match of {
        Zero::Text => Value::Str(Seq::empty()),
        Zero::Int => Value::Int(0),
        Zero::Real => Value::Real(0),
        Zero::Bool => Value::Bool(false),
        Zero::Enum(names) => Value::Str(
            if names@.len() > 0 {
                names@[0]@
            } else {
                Seq::empty()
            },
        ),
        Zero::EnumOpen(_) | Zero::Message => Value::Missing,
        Zero::Open(name) => (w.env.opened)(open_zero(name@)).value,
    }
}

/// Whether the zero value of each field without a type is one value, no list of one.
pub(super) open spec fn zeros_single(q: Asked) -> bool {
    forall|name: Text|
        one(#[trigger] zero(q, Typing::Unknown(name))) == zero(q, Typing::Unknown(name))
}

/// The zero value of a type is the one that the meaning gives it.
pub(super) proof fn lemma_zero_is(q: Asked, w: World, of: Zero, typing: Typing)
    requires
        q.env == w.env,
        zero_is(of, typing),
    ensures
        zero_value(w, of) == zero(q, typing),
{
}

/// Whether steps are names alone, with no place and no key.
pub(super) open spec fn names_only(steps: Seq<Step>) -> bool {
    forall|k: int| 0 <= k < steps.len() ==> (#[trigger] steps[k]) is Name
}

/// Whether the schema says of one of some steps that it is a repeated field.
pub(super) open spec fn repeated_at(of: Typing, steps: Seq<Step>, k: int) -> bool {
    stepped(typed_after(of, steps.take(k)), steps[k]).1
}

/// Whether nothing is unnested for a path: no field of it is repeated, but the last
/// where its list is read whole.
pub(super) open spec fn nothing_unnested(of: Typing, steps: Seq<Step>, all: bool) -> bool {
    forall|k: int|
        0 <= k < steps.len() && #[trigger] repeated_at(of, steps, k) ==> all && k == steps.len() - 1
}

/// Whether the last field is a repeated one.
pub(super) open spec fn last_repeated(of: Typing, steps: Seq<Step>) -> bool {
    steps.len() > 0 && repeated_at(of, steps, steps.len() - 1)
}

/// What a path of an event reads: its list where it is a repeated field that is read
/// whole, else its value.
pub(super) open spec fn event_value(
    q: Asked,
    of: Seen,
    root: Root,
    under: Seq<Step>,
    all: bool,
) -> Value {
    if all && last_repeated(start(root), under) {
        listing(list_at(q, of, root, under))
    } else {
        value_under(q, of, root, under)
    }
}

/// Whether an event has a value of the shape that the schema gives it: a field that is
/// not repeated has no list of one value, and a repeated one no list or nothing as an
/// element.
pub(super) open spec fn shaped(of: Seen, root: Root, under: Seq<Step>) -> bool {
    let v = column(Value::Map(of.event), spelled(under));
    if last_repeated(start(root), under) {
        forall|i: int|
            0 <= i < elements(v).len() ==> !((#[trigger] elements(v)[i]) is List) && !(elements(
                v,
            )[i] is Missing)
    } else {
        one(v) == v
    }
}

/// Whether a path reads the seconds of a time, which has no column of its own.
pub(super) open spec fn of_a_time(root: Root, under: Seq<Step>) -> bool {
    under.len() > 1 && under.last() == Step::Name("seconds"@) && typed_after(
        start(root),
        under.drop_last(),
    ) == Typing::Message("google.protobuf.Timestamp"@)
}

/// The paths whose columns are proved: names alone, none of them unnested, that the
/// source has no name of its own for, and that are no part of a time.
pub(super) open spec fn told_of(of: Seen, root: Root, under: Seq<Step>, all: bool) -> bool {
    &&& of.there
    &&& under.len() > 0
    &&& names_only(under)
    &&& reader_steps(under)
    &&& nothing_unnested(start(root), under, all)
    &&& own_under(of.from, root, under) is None
    &&& !of_a_time(root, under)
    &&& shaped(of, root, under)
}

/// Whether a term, set in an event's own row, is worth the value of each path that its
/// column is read for.
pub(super) open spec fn set_right(source: Source, name: Text, term: Term) -> bool {
    forall|q: Asked, w: World, s: Scope, of: Seen, under: Seq<Step>, all: bool|
        #![trigger worth(w, term, s, event_value(q, of, own_root(source), under, all))]
        q.env == w.env && s.row == of.event && name == spelled(under) && told_of(
            of,
            own_root(source),
            under,
            all,
        ) ==> worth(w, term, s, event_value(q, of, own_root(source), under, all))
}

/// Whether a source has the messages of the UDM schema.
pub(super) open spec fn is_message(source: Source) -> bool {
    source is Events || source is Graph || source is Detections
}

/// The column that some typed steps are read from, of an element or of the event.
pub(super) open spec fn column_read(element: Option<Text>, steps: Seq<Said>) -> Text {
    match element {
        None => written_as(steps),
        Some(of) => if written_as(steps).len() == 0 {
            of
        } else {
            of + "."@ + written_as(steps)
        },
    }
}

/// What a row has in a column, as a term reads it.
pub(super) open spec fn cell_of(at: Scope, name: Text) -> Value {
    one(column(Value::Map(at.row), name))
}

/// Whether every step is a field.
pub(super) open spec fn all_fields(steps: Seq<Typed>) -> bool {
    forall|k: int| 0 <= k < steps.len() ==> (#[trigger] steps[k]) is Field
}

/// Whether a typed path is that of these steps, as `fields::walk` types it.
pub(super) open spec fn typed_as(
    steps: Seq<Typed>,
    zero: Zero,
    list: bool,
    timed: bool,
    root: Root,
    raw: Seq<Raw>,
) -> bool {
    let under = raw.map_values(|step: Raw| step_of(step));
    &&& all_said(steps) == walked(root, raw).steps
    &&& list == ends_repeated(all_said(steps))
    &&& names_only(under) ==> zero_is(zero, typed_after(start(root), under)) && (timed
        ==> of_a_time(root, under))
}

/// A typed step without its type.
spec fn untyped(step: Said) -> Step {
    match step {
        Said::Field(name, _) => Step::Name(name),
        Said::Index(at) => Step::Place(at),
        Said::Key(key) | Said::Label(key) => Step::Key(key),
    }
}

/// The text of typed steps is that of the steps.
proof fn lemma_untyped_text(steps: Seq<Said>)
    ensures
        written_as(steps) == spelled(steps.map_values(|step: Said| untyped(step))),
    decreases steps.len(),
{
    if steps.len() > 0 {
        lemma_untyped_text(steps.drop_last());
        let bare = steps.map_values(|step: Said| untyped(step));
        assert(bare.drop_last() =~= steps.drop_last().map_values(|step: Said| untyped(step)));
        assert(with_step(written_as(steps.drop_last()), steps.last()) =~= then(
            spelled(bare.drop_last()),
            bare.last(),
        ));
    }
}

/// A walked path has the steps it was walked by.
proof fn lemma_walked_steps(root: Root, raw: Seq<Raw>)
    ensures
        walked(root, raw).steps.map_values(|step: Said| untyped(step)) == raw.map_values(
            |step: Raw| step_of(step),
        ),
    decreases raw.len(),
{
    let bare = |step: Said| untyped(step);
    let under = raw.map_values(|step: Raw| step_of(step));
    if raw.len() == 0 {
        assert(walked(root, raw).steps.map_values(bare) =~= under);
    } else {
        let before = raw.drop_last();
        lemma_walked_steps(root, before);
        let w = walked(root, before);
        assert(under.drop_last() =~= before.map_values(|step: Raw| step_of(step)));
        assert(w.steps.map_values(bare).len() == w.steps.len());
        let now = walked(root, raw);
        assert(now == walk_step(w, raw.last()));
        assert(now.steps.len() == raw.len());
        assert forall|k: int| 0 <= k < raw.len() implies untyped(#[trigger] now.steps[k])
            == under[k] by {
            if k < before.len() {
                assert(w.steps.map_values(bare)[k] == untyped(w.steps[k]));
                assert(under.drop_last()[k] == under[k]);
            }
        }
        assert(now.steps.map_values(bare) =~= under);
    }
}

/// The type behind steps and one more.
proof fn lemma_type_behind(of: Typing, steps: Seq<Step>)
    requires
        steps.len() > 0,
    ensures
        typed_after(of, steps) == stepped(typed_after(of, steps.drop_last()), steps.last()).0,
    decreases steps.len(),
{
    let next = stepped(of, steps[0]).0;
    if steps.len() == 1 {
        assert(steps.skip(1) =~= Seq::<Step>::empty());
        assert(steps.drop_last() =~= Seq::<Step>::empty());
    } else {
        assert(steps.skip(1).drop_last() =~= steps.drop_last().skip(1));
        assert(steps.skip(1).last() == steps.last());
        assert(steps.drop_last()[0] == steps[0]);
        lemma_type_behind(next, steps.skip(1));
    }
}

/// The message that a path of names is walked to.
proof fn lemma_walked_at(root: Root, raw: Seq<Raw>)
    requires
        names_only(raw.map_values(|step: Raw| step_of(step))),
    ensures
        walked(root, raw).at == message_in(
            typed_after(start(root), raw.map_values(|step: Raw| step_of(step))),
        ),
    decreases raw.len(),
{
    let under = raw.map_values(|step: Raw| step_of(step));
    if raw.len() > 0 {
        let before = raw.drop_last();
        assert(under.drop_last() =~= before.map_values(|step: Raw| step_of(step)));
        assert forall|k: int| 0 <= k < under.drop_last().len() implies (
        #[trigger] under.drop_last()[k]) is Name by {
            assert(under[k] is Name);
        }
        lemma_walked_at(root, before);
        lemma_type_behind(start(root), under);
        assert(walked(root, raw) == walk_step(walked(root, before), raw.last()));
        assert(under[under.len() - 1] is Name);
        assert(under.last() == step_of(raw.last()));
        lemma_member(typed_after(start(root), under.drop_last()), under.last()->Name_0);
    } else {
        assert(under =~= Seq::<Step>::empty());
    }
}

/// A field of a message, as the walk and as the meaning have it.
pub(super) proof fn lemma_member(of: Typing, name: Text)
    ensures
        member(message_in(of), name) == (
            message_in(stepped(of, Step::Name(name)).0),
            stepped(of, Step::Name(name)).1,
        ),
{
}

/// Which fields of a walked path are repeated: behind names alone, none but one that the
/// schema makes so, and where the whole path is of names, each of those.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_walked_repeats(root: Root, raw: Seq<Raw>, k: int)
    requires
        0 <= k < raw.len(),
        names_only(raw.map_values(|step: Raw| step_of(step)).take(k + 1)),
    ensures
        ({
            let under = raw.map_values(|step: Raw| step_of(step));
            &&& walked(root, raw).steps.len() == raw.len()
            &&& walked(root, raw).steps[k] matches Said::Field(_, true) ==> repeated_at(
                start(root),
                under,
                k,
            )
            &&& names_only(under) && repeated_at(start(root), under, k) ==> (walked(
                root,
                raw,
            ).steps[k] matches Said::Field(_, true))
        }),
    decreases raw.len(),
{
    let under = raw.map_values(|step: Raw| step_of(step));
    let before = raw.drop_last();
    let less = before.map_values(|step: Raw| step_of(step));
    let w = walked(root, before);
    let now = walked(root, raw);
    assert(now == walk_step(w, raw.last()));
    lemma_walked_steps(root, raw);
    lemma_walked_steps(root, before);
    assert(now.steps.map_values(|step: Said| untyped(step)).len() == now.steps.len());
    assert(w.steps.map_values(|step: Said| untyped(step)).len() == w.steps.len());
    assert(under.drop_last() =~= less);
    assert(under.take(k + 1)[k] is Name);
    if k == raw.len() - 1 {
        assert(under.take(k + 1) =~= under);
        assert(under.take(k) =~= less);
        assert forall|j: int| 0 <= j < less.len() implies (#[trigger] less[j]) is Name by {
            assert(under[j] is Name);
        }
        lemma_walked_at(root, before);
        assert(under[k] == step_of(raw.last()));
        lemma_member(typed_after(start(root), less), under[k]->Name_0);
        assert(now.steps =~= w.steps.push(
            Said::Field(under[k]->Name_0, member(w.at, under[k]->Name_0).1),
        ));
    } else {
        assert(less.take(k + 1) =~= under.take(k + 1));
        assert(less.take(k) =~= under.take(k));
        lemma_walked_repeats(root, before, k);
        assert(names_only(under) ==> names_only(less)) by {
            if names_only(under) {
                assert forall|j: int| 0 <= j < less.len() implies (#[trigger] less[j]) is Name by {
                    assert(under[j] is Name);
                }
                assert(under[raw.len() - 1] is Name);
            }
        }
        match raw.last() {
            Raw::Name(_) => {
                assert(now.steps[k] == w.steps[k]);
            },
            Raw::Key(key) => {
                assert(now.steps[k] is Field ==> now.steps[k]->Field_1 == false);
                assert(under[raw.len() - 1] is Key);
            },
            Raw::Number(_) => {
                assert(under[raw.len() - 1] is Place);
                assert(now.steps[k] == w.steps[k] || now.steps[k] == not_unnested(w.steps[k]));
            },
        }
    }
}

/// The text of the first steps of a walked path is that of the steps it was walked by.
pub(super) proof fn lemma_first_steps(root: Root, raw: Seq<Raw>, n: int)
    requires
        0 <= n <= raw.len(),
    ensures
        walked(root, raw).steps.len() == raw.len(),
        written_as(walked(root, raw).steps.take(n)) == spelled(
            raw.map_values(|step: Raw| step_of(step)).take(n),
        ),
{
    let steps = walked(root, raw).steps;
    let bare = |step: Said| untyped(step);
    lemma_walked_steps(root, raw);
    assert(steps.map_values(bare).len() == steps.len());
    lemma_untyped_text(steps.take(n));
    assert(steps.take(n).map_values(bare) =~= steps.map_values(bare).take(n));
}

/// The types that a path without a key is walked through, and which repeated fields are
/// unnested for it: each but those of which a place picks an element.
pub(super) proof fn lemma_walked_places(root: Root, raw: Seq<Raw>)
    requires
        forall|k: int| 0 <= k < raw.len() ==> !((#[trigger] raw[k]) is Key),
    ensures
        ({
            let under = raw.map_values(|step: Raw| step_of(step));
            &&& walked(root, raw).steps.len() == raw.len()
            &&& walked(root, raw).at == message_in(typed_after(start(root), under))
            &&& forall|k: int|
                0 <= k < raw.len() && #[trigger] repeated_at(start(root), under, k) ==> (walked(
                    root,
                    raw,
                ).steps[k] matches Said::Field(_, true)) || k + 1 < raw.len() && raw[k
                    + 1] is Number
        }),
    decreases raw.len(),
{
    let under = raw.map_values(|step: Raw| step_of(step));
    let of = start(root);
    if raw.len() > 0 {
        let before = raw.drop_last();
        let less = before.map_values(|step: Raw| step_of(step));
        assert forall|k: int| 0 <= k < before.len() implies !((#[trigger] before[k]) is Key) by {
            assert(raw[k] == before[k]);
        }
        lemma_walked_places(root, before);
        let n = before.len() as int;
        let last = step_of(raw.last());
        assert(under =~= less.push(last));
        super::fields::lemma_typed_push(of, less, last);
        assert(walked(root, raw) == walk_step(walked(root, before), raw.last()));
        assert forall|k: int| 0 <= k < raw.len() && #[trigger] repeated_at(of, under, k) implies (
        walked(root, raw).steps[k] matches Said::Field(_, true)) || k + 1 < raw.len() && raw[k
            + 1] is Number by {
            assert(under.take(k) =~= less.take(k));
            if k < n {
                assert(under[k] == less[k]);
                assert(repeated_at(of, less, k));
                if k + 1 < n {
                    assert(raw[k + 1] == before[k + 1]);
                }
            } else {
                assert(less.take(k) =~= less);
            }
        }
    }
}

/// The text of some steps in a row is that of the steps the path was walked by.
pub(super) proof fn lemma_steps_between(root: Root, raw: Seq<Raw>, a: int, b: int)
    requires
        0 <= a <= b <= raw.len(),
    ensures
        walked(root, raw).steps.len() == raw.len(),
        written_as(walked(root, raw).steps.subrange(a, b)) == spelled(
            raw.map_values(|step: Raw| step_of(step)).subrange(a, b),
        ),
{
    let steps = walked(root, raw).steps;
    let bare = |step: Said| untyped(step);
    lemma_walked_steps(root, raw);
    assert(steps.map_values(bare).len() == steps.len());
    lemma_untyped_text(steps.subrange(a, b));
    assert(steps.subrange(a, b).map_values(bare) =~= steps.map_values(bare).subrange(a, b));
}

/// One step less in front is one place less.
pub(super) proof fn lemma_repeated_behind(of: Typing, steps: Seq<Step>, k: int)
    requires
        0 <= k < steps.len() - 1,
    ensures
        repeated_at(stepped(of, steps[0]).0, steps.skip(1), k) == repeated_at(of, steps, k + 1),
{
    assert(steps.take(k + 1).skip(1) =~= steps.skip(1).take(k));
    assert(steps.take(k + 1)[0] == steps[0]);
    assert(steps.skip(1)[k] == steps[k + 1]);
}

/// The text of names behind a text.
pub(super) open spec fn dotted_all(before: Text, steps: Seq<Step>) -> Text
    decreases steps.len(),
{
    if steps.len() == 0 {
        before
    } else {
        dotted_all(then(before, steps[0]), steps.skip(1))
    }
}

/// It is that text with each name behind it.
pub(super) proof fn lemma_dotted_all(first: Seq<Step>, steps: Seq<Step>)
    ensures
        dotted_all(spelled(first), steps) == spelled(first + steps),
    decreases steps.len(),
{
    if steps.len() == 0 {
        assert(first + steps =~= first);
    } else {
        let more = first.push(steps[0]);
        assert(more.drop_last() =~= first);
        assert(more + steps.skip(1) =~= first + steps);
        lemma_dotted_all(more, steps.skip(1));
    }
}

/// A path of names of which nothing is unnested reads one column of a copy.
proof fn lemma_in_copy(
    copy: Map<Seq<Text>, nat>,
    of: Typing,
    value: Value,
    before: Text,
    names: Seq<Text>,
    steps: Seq<Step>,
)
    requires
        names_only(steps),
        nothing_unnested(of, steps, false),
    ensures
        in_copy(copy, of, value, before, names, steps) == looked(value, dotted_all(before, steps)),
    decreases steps.len(),
{
    if steps.len() > 0 {
        let next = stepped(of, steps[0]).0;
        let rest = steps.skip(1);
        assert(steps[0] is Name);
        assert(steps.take(0) =~= Seq::<Step>::empty());
        assert(!repeated_at(of, steps, 0));
        assert forall|k: int| 0 <= k < rest.len() implies (#[trigger] rest[k]) is Name by {
            assert(steps[k + 1] is Name);
        }
        assert forall|k: int| 0 <= k < rest.len() implies !(#[trigger] repeated_at(
            next,
            rest,
            k,
        )) by {
            lemma_repeated_behind(of, steps, k);
        }
        let name = steps[0]->Name_0;
        assert(dotted(before, name) =~= then(before, steps[0]));
        lemma_in_copy(copy, next, value, dotted(before, name), names.push(name), rest);
    }
}

/// A path of names of which nothing but the last is repeated reaches the elements of one
/// column.
proof fn lemma_reached(of: Typing, value: Value, before: Text, steps: Seq<Step>)
    requires
        names_only(steps),
        nothing_unnested(of, steps, true),
        last_repeated(of, steps),
    ensures
        reached(of, value, before, steps) == elements(looked(value, dotted_all(before, steps))),
    decreases steps.len(),
{
    let next = stepped(of, steps[0]).0;
    let rest = steps.skip(1);
    assert(steps[0] is Name);
    assert(steps.take(0) =~= Seq::<Step>::empty());
    let name = steps[0]->Name_0;
    assert(dotted(before, name) =~= then(before, steps[0]));
    reveal_with_fuel(dotted_all, 2);
    if steps.len() == 1 {
        assert(repeated_at(of, steps, 0));
        assert(rest =~= Seq::<Step>::empty());
    } else {
        assert(!repeated_at(of, steps, 0));
        assert forall|k: int| 0 <= k < rest.len() implies (#[trigger] rest[k]) is Name by {
            assert(steps[k + 1] is Name);
        }
        assert forall|k: int| 0 <= k < rest.len() && #[trigger] repeated_at(next, rest, k) implies k
            == rest.len() - 1 by {
            lemma_repeated_behind(of, steps, k);
        }
        lemma_repeated_behind(of, steps, rest.len() - 1);
        lemma_reached(next, value, dotted(before, name), rest);
    }
}

/// The value of a path that is proved: its column, or the zero value of its type.
pub(super) proof fn lemma_value_told(q: Asked, of: Seen, root: Root, under: Seq<Step>, all: bool)
    requires
        told_of(of, root, under, all),
        !last_repeated(start(root), under),
    ensures
        event_value(q, of, root, under, all) == or_zero(
            q,
            typed_after(start(root), under),
            one(column(Value::Map(of.event), spelled(under))),
        ),
{
    assert(nothing_unnested(start(root), under, false)) by {
        assert forall|k: int| 0 <= k < under.len() implies !(#[trigger] repeated_at(
            start(root),
            under,
            k,
        )) by {}
    }
    lemma_in_copy(of.copy, start(root), record(of), Seq::empty(), Seq::empty(), under);
    lemma_dotted_all(Seq::empty(), under);
    assert(spelled(Seq::<Step>::empty()) == Seq::<char>::empty());
    assert(Seq::<Step>::empty() + under =~= under);
    lemma_no_key(under);
    lemma_not_empty(under);
}

/// Names alone have no key.
pub(super) proof fn lemma_no_key(steps: Seq<Step>)
    requires
        names_only(steps),
    ensures
        !has_key(steps),
{
}

/// The text of a path is not empty.
pub(super) proof fn lemma_not_empty(steps: Seq<Step>)
    requires
        steps.len() > 0,
        reader_steps(steps),
        names_only(steps),
    ensures
        spelled(steps).len() > 0,
{
    assert(steps[steps.len() - 1] is Name);
}

/// The list of a path that is proved, as its column is read: an absent one is empty.
pub(super) proof fn lemma_list_told(q: Asked, of: Seen, root: Root, under: Seq<Step>, all: bool)
    requires
        told_of(of, root, under, all),
        last_repeated(start(root), under),
    ensures
        all,
        ({
            let v = one(column(Value::Map(of.event), spelled(under)));
            event_value(q, of, root, under, all) == if v is Missing {
                Value::List(Seq::empty())
            } else {
                v
            }
        }),
{
    assert(repeated_at(start(root), under, under.len() - 1));
    lemma_reached(start(root), record(of), Seq::empty(), under);
    lemma_dotted_all(Seq::empty(), under);
    assert(spelled(Seq::<Step>::empty()) == Seq::<char>::empty());
    assert(Seq::<Step>::empty() + under =~= under);
    lemma_not_empty(under);
    let v = column(Value::Map(of.event), spelled(under));
    let items = elements(v);
    let typed = typed_after(start(root), under);
    lemma_each_listed(q, typed, items);
    assert(list_at(q, of, root, under) == items);
    if v is Missing {
        assert(one(Value::List(items)) == Value::List(Seq::<Value>::empty()));
    } else if !(v is List) {
        assert(items =~= seq![v]);
        assert(one(Value::List(items)) == one(items[0]));
    } else if items.len() == 1 {
        assert(one(v) == one(items[0]));
        assert(one(items[0]) == items[0]);
    }
}

/// The list of a path that is proved, a repeated field read whole: the elements of its column.
pub(super) proof fn lemma_list_reached(q: Asked, of: Seen, root: Root, under: Seq<Step>)
    requires
        told_of(of, root, under, true),
        last_repeated(start(root), under),
    ensures
        ({
            let v = column(Value::Map(of.event), spelled(under));
            &&& list_at(q, of, root, under) == elements(v)
            &&& opentide_semantics::value::listed(or_none(one(v))) == elements(v)
            &&& forall|i: int|
                0 <= i < elements(v).len() ==> !((#[trigger] elements(v)[i]) is Missing)
        }),
{
    assert(repeated_at(start(root), under, under.len() - 1));
    lemma_reached(start(root), record(of), Seq::empty(), under);
    lemma_dotted_all(Seq::empty(), under);
    assert(spelled(Seq::<Step>::empty()) == Seq::<char>::empty());
    assert(Seq::<Step>::empty() + under =~= under);
    lemma_not_empty(under);
    let v = column(Value::Map(of.event), spelled(under));
    let items = elements(v);
    lemma_each_listed(q, typed_after(start(root), under), items);
    if v is List && items.len() == 1 {
        assert(one(v) == one(items[0]));
        assert(one(items[0]) == items[0]);
        assert(opentide_semantics::value::listed(one(v)) =~= items);
    }
}

/// A path of names of which nothing is repeated reaches one column.
pub(super) proof fn lemma_reached_one(of: Typing, value: Value, before: Text, steps: Seq<Step>)
    requires
        names_only(steps),
        nothing_unnested(of, steps, false),
    ensures
        reached(of, value, before, steps) == seq![looked(value, dotted_all(before, steps))],
    decreases steps.len(),
{
    if steps.len() > 0 {
        let next = stepped(of, steps[0]).0;
        let rest = steps.skip(1);
        assert(steps[0] is Name);
        assert(steps.take(0) =~= Seq::<Step>::empty());
        assert(!repeated_at(of, steps, 0));
        assert forall|k: int| 0 <= k < rest.len() implies (#[trigger] rest[k]) is Name by {
            assert(steps[k + 1] is Name);
        }
        assert forall|k: int| 0 <= k < rest.len() implies !(#[trigger] repeated_at(
            next,
            rest,
            k,
        )) by {
            lemma_repeated_behind(of, steps, k);
        }
        let name = steps[0]->Name_0;
        assert(dotted(before, name) =~= then(before, steps[0]));
        lemma_reached_one(next, value, dotted(before, name), rest);
    }
}

/// The list of a path that is proved and has no repeated field: its one value, or the zero
/// value of its type.
pub(super) proof fn lemma_value_reached(q: Asked, of: Seen, root: Root, under: Seq<Step>)
    requires
        told_of(of, root, under, true),
        !last_repeated(start(root), under),
    ensures
        ({
            let v = column(Value::Map(of.event), spelled(under));
            &&& one(v) == v
            &&& list_at(q, of, root, under) == opentide_semantics::value::listed(
                or_zero(q, typed_after(start(root), under), v),
            )
        }),
{
    assert(nothing_unnested(start(root), under, false)) by {
        assert forall|k: int| 0 <= k < under.len() implies !(#[trigger] repeated_at(
            start(root),
            under,
            k,
        )) by {}
    }
    lemma_reached_one(start(root), record(of), Seq::empty(), under);
    lemma_dotted_all(Seq::empty(), under);
    assert(spelled(Seq::<Step>::empty()) == Seq::<char>::empty());
    assert(Seq::<Step>::empty() + under =~= under);
    lemma_not_empty(under);
    let v = column(Value::Map(of.event), spelled(under));
    let typed = typed_after(start(root), under);
    let one_list = opentide_semantics::value::listed(or_zero(q, typed, v));
    let found = seq![v];
    let lists = Seq::new(
        found.len(),
        |i: int| opentide_semantics::value::listed(or_zero(q, typed, found[i])),
    );
    assert(lists =~= seq![one_list]);
    reveal_with_fuel(Seq::flatten, 2);
    assert(lists.drop_first() =~= Seq::<Seq<Value>>::empty());
    assert(lists.flatten() =~= one_list);
}

/// The lists of values that are no lists are, one behind the other, those values.
proof fn lemma_each_listed(q: Asked, typed: Typing, items: Seq<Value>)
    requires
        forall|i: int|
            0 <= i < items.len() ==> !((#[trigger] items[i]) is List) && !(items[i] is Missing),
    ensures
        Seq::new(
            items.len(),
            |i: int| opentide_semantics::value::listed(or_zero(q, typed, items[i])),
        ).flatten() == items,
    decreases items.len(),
{
    let of = |items: Seq<Value>|
        Seq::new(
            items.len(),
            |i: int| opentide_semantics::value::listed(or_zero(q, typed, items[i])),
        );
    let lists = of(items);
    if items.len() == 0 {
        assert(lists =~= Seq::<Seq<Value>>::empty());
        assert(lists.flatten() =~= items);
    } else {
        let rest = items.skip(1);
        assert(lists.skip(1) =~= of(rest));
        assert(lists.drop_first() =~= of(rest));
        lemma_each_listed(q, typed, rest);
        assert(lists.first() =~= seq![items[0]]);
        assert(lists.flatten() == lists.first() + lists.drop_first().flatten());
        assert(lists.flatten() =~= items);
    }
}

/// A column that is the text of a path of names is no other path's.
pub(super) proof fn lemma_same_path(root: Root, raw: Seq<Raw>, n: int, under: Seq<Step>)
    requires
        0 <= n <= raw.len(),
        reader_steps(raw.map_values(|step: Raw| step_of(step))),
        reader_steps(under),
        written_as(walked(root, raw).steps.take(n)) == spelled(under),
    ensures
        under == raw.map_values(|step: Raw| step_of(step)).take(n),
{
    let all = raw.map_values(|step: Raw| step_of(step));
    lemma_first_steps(root, raw, n);
    assert forall|i: int| 0 <= i < n implies (#[trigger] all.take(n)[i] matches Step::Name(name)
        ==> reader_name(name)) by {
        assert(all.take(n)[i] == all[i]);
    }
    lemma_spelled_unique(under, all.take(n));
}

/// A value, or an empty list where there is none.
pub(super) open spec fn or_none(v: Value) -> Value {
    if v is Missing {
        Value::List(Seq::empty())
    } else {
        v
    }
}

/// The list of the first repeated field of a path is set right: the paths that its column
/// is read for are the one that ends there, read whole.
pub(super) proof fn lemma_list_set(
    source: Source,
    steps: Seq<Typed>,
    raw: Seq<Raw>,
    i: int,
    term: Term,
)
    requires
        0 <= i < steps.len(),
        steps[i] matches Typed::Field { repeated, .. } && repeated,
        all_said(steps) == walked(own_root(source), raw).steps,
        reader_steps(raw.map_values(|step: Raw| step_of(step))),
        all_fields(steps.take(i + 1)) ==> forall|w: World, s: Scope| #[trigger]
            worth(w, term, s, or_none(cell_of(s, written_as(all_said(steps).take(i + 1))))),
    ensures
        set_right(source, written_as(all_said(steps).take(i + 1)), term),
{
    let root = own_root(source);
    let name = written_as(all_said(steps).take(i + 1));
    let all_under = raw.map_values(|step: Raw| step_of(step));
    lemma_first_steps(root, raw, 0);
    assert(all_said(steps).len() == steps.len());
    lemma_first_steps(root, raw, i + 1);
    assert forall|q: Asked, w: World, s: Scope, of: Seen, under: Seq<Step>, all: bool|
        #![trigger worth(w, term, s, event_value(q, of, root, under, all))]
        q.env == w.env && s.row == of.event && name == spelled(under) && told_of(
            of,
            root,
            under,
            all,
        ) implies worth(w, term, s, event_value(q, of, root, under, all)) by {
        lemma_same_path(root, raw, i + 1, under);
        lemma_walked_repeats(root, raw, i);
        assert(all_said(steps)[i] == said(steps[i]));
        assert(under.take(i) =~= all_under.take(i));
        assert(under[i] == all_under[i]);
        assert(repeated_at(start(root), under, i));
        lemma_fields_are(root, steps, raw, i + 1);
        lemma_list_told(q, of, root, under, all);
        assert(worth(w, term, s, or_none(cell_of(s, name))));
    }
}

/// Steps whose first ones are names are typed as fields there.
pub(super) proof fn lemma_fields_are(root: Root, steps: Seq<Typed>, raw: Seq<Raw>, n: int)
    requires
        0 <= n <= raw.len(),
        all_said(steps) == walked(root, raw).steps,
        names_only(raw.map_values(|step: Raw| step_of(step)).take(n)),
    ensures
        all_fields(steps.take(n)),
{
    let bare = |step: Said| untyped(step);
    let under = raw.map_values(|step: Raw| step_of(step));
    lemma_walked_steps(root, raw);
    assert(all_said(steps).map_values(bare).len() == steps.len());
    assert forall|k: int| 0 <= k < n implies (#[trigger] steps.take(n)[k]) is Field by {
        assert(under.take(n)[k] is Name);
        assert(all_said(steps).map_values(bare)[k] == untyped(said(steps[k])));
    }
}

/// The value of a path of which nothing is unnested is set right.
pub(super) proof fn lemma_value_set(
    source: Source,
    steps: Seq<Typed>,
    zero: Zero,
    raw: Seq<Raw>,
    list: bool,
    timed: bool,
    term: Term,
)
    requires
        typed_as(steps, zero, list, timed, own_root(source), raw),
        reader_steps(raw.map_values(|step: Raw| step_of(step))),
        all_fields(steps) && !timed ==> forall|w: World, s: Scope| #[trigger]
            worth(w, term, s, filled(w, list, zero, cell_of(s, written_as(all_said(steps))))),
    ensures
        set_right(source, written_as(all_said(steps)), term),
{
    let root = own_root(source);
    let name = written_as(all_said(steps));
    let bare = raw.map_values(|step: Raw| step_of(step));
    let n = raw.len() as int;
    lemma_first_steps(root, raw, n);
    assert(all_said(steps).take(n) =~= all_said(steps));
    assert(bare.take(n) =~= bare);
    assert(steps.take(n) =~= steps);
    assert forall|q: Asked, w: World, s: Scope, of: Seen, under: Seq<Step>, all: bool|
        #![trigger worth(w, term, s, event_value(q, of, root, under, all))]
        q.env == w.env && s.row == of.event && name == spelled(under) && told_of(
            of,
            root,
            under,
            all,
        ) implies worth(w, term, s, event_value(q, of, root, under, all)) by {
        lemma_same_path(root, raw, n, under);
        assert(under == bare);
        lemma_fields_are(root, steps, raw, n);
        lemma_walked_repeats(root, raw, n - 1);
        let cell = cell_of(s, name);
        assert(worth(w, term, s, filled(w, list, zero, cell)));
        if last_repeated(start(root), under) {
            assert(all_said(steps).last() == all_said(steps)[n - 1]);
            lemma_list_told(q, of, root, under, all);
        } else {
            assert(!ends_repeated(all_said(steps)));
            lemma_value_told(q, of, root, under, all);
            lemma_zero_is(q, w, zero, typed_after(start(root), under));
        }
    }
}

/// What stands for a value that is not there: an empty list for a list, else the zero value.
pub(super) open spec fn stand_in(w: World, list: bool, zero: Zero) -> Value {
    if list {
        Value::List(Seq::empty())
    } else {
        zero_value(w, zero)
    }
}

/// What a column holds where it has a zero value: an empty list for a list.
pub(super) open spec fn filled(w: World, list: bool, zero: Zero, cell: Value) -> Value {
    if list {
        or_none(cell)
    } else if cell is Missing {
        zero_value(w, zero)
    } else {
        cell
    }
}

} // verus!
