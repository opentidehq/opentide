//! What a field path reads: its type in the UDM catalogue, so that an absent
//! field has the zero value of that type, and each event variable's input,
//! the source with those values and its repeated fields unnested.
//!
//! Verus: pending #5246

use std::collections::BTreeSet;

use opentide_core::ByteSpan;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value};
use vstd::prelude::*;
use vstd::slice::slice_subrange;

#[cfg(verus_keep_ghost)]
use super::captures::lemma_nothing;
#[cfg(verus_keep_ghost)]
use super::catalogue::{
    enum_at, is_plain, meant, message_of, plain_at, typing_of, zero_is_plain, zero_of_enum,
};
use super::catalogue::{field_of, has_field, is_time, nowhere, start_at, zero_at};
use super::coded::or_else;
#[cfg(verus_keep_ghost)]
use super::expr::lemma_placed_worth;
#[cfg(verus_keep_ghost)]
use super::fits::{has, input_grows, own_root, source_root};
#[cfg(verus_keep_ghost)]
use super::meaning::asked::{Step as Meant, Typing};
#[cfg(verus_keep_ghost)]
use super::meaning::fields::{start, step_of, stepped, typed_after};
use super::named::Names;
#[cfg(verus_keep_ghost)]
use super::numbers::lemma_open_worth;
#[cfg(verus_keep_ghost)]
use super::own::{
    all_fields, cell_of, column_read, filled, is_message, lemma_list_set, lemma_member,
    lemma_value_set, names_only, of_a_time, or_none, set_right, stand_in, typed_as, zero_value,
};
#[cfg(verus_keep_ghost)]
use super::own_rows::sets_over;
#[cfg(verus_keep_ghost)]
use super::spelled::unique::reader_steps;
#[cfg(verus_keep_ghost)]
use super::spelled::{
    Said, all_said, below_root, consumed, ends_repeated, escaped, message_in, named_root,
    not_unnested, read_name, said, walked, with_step, written_as,
};
use crate::eql::value::written as number;
/// A step as the query writes it: `.name`, `["k"]` or `[0]`.
pub(super) use opentide_yaral::reading::Step as Raw;

use super::columns::epoch_seconds;
#[cfg(verus_keep_ghost)]
use crate::called::made_call;
use crate::called::plain_call;
use crate::cast::{as_a, count};
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Constant, Duration, Plan, Predicate, Term};
#[cfg(verus_keep_ghost)]
use crate::made::{each_pair, pair, plainly};
use crate::profile::Profile;
use crate::texts::number::double;
#[cfg(verus_keep_ghost)]
use crate::told::{lemma_constant_worth, lemma_plain_gives, lemma_text_worth, worth};
use crate::words::{DropKeep, Fraction, Kind, Maps, Truth};

/// Names, letter by letter.
#[cfg(verus_keep_ghost)]
macro_rules! letters {
    ($($name:literal)*) => { verus_proof_expr! {{ $( reveal_strlit($name); )* }} };
}

/// One step of a path.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) enum Step {
    /// `.name`. `repeated` is what the catalogue says, unless an index or a
    /// label key already picked one element.
    Field { name: String, repeated: bool },
    /// `[0]`.
    Index(i64),
    /// `["k"]` on a list of labels: the value of the entry with that key.
    Label(String),
    /// `["k"]` on a map.
    Key(String),
}

/// What a path reads when the event does not have it.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub(super) enum Zero {
    Text,
    Int,
    Real,
    Bool,
    /// An enum's first value, which says that it is unspecified or unknown. All
    /// its values are here.
    Enum(&'static [String]),
    /// An enum none of whose values on the page has the number 0. The value
    /// stays missing, which like that value is none of the listed ones.
    EnumOpen(&'static [String]),
    /// A message, such as a whole `principal`: left as it is.
    Message,
    /// The catalogue does not have the field.
    Open,
}

#[verus_verify]
impl Zero {
    #[verus_spec(r =>
        ensures
            r is None <==> self is Message || self is EnumOpen,
            profile.says().language == "yaral"@ ==> forall|w: World, s: Scope|
                #![trigger worth(w, r->0, s, zero_value(w, *self))]
                r is Some ==> worth(w, r->0, s, zero_value(w, *self)),
    )]
    pub(super) fn term(&self, profile: &Profile) -> Option<Term> {
        let of = match self {
            Self::Int => Constant::Int(0),
            Self::Real => Constant::Real(double(0)),
            Self::Bool => Constant::Bool(false),
            Self::Message | Self::EnumOpen(_) => return None,
            Self::Open => {
                let why = profile.unknown("uncatalogued_type");
                let made = Term::any(&why);
                proof! {
                    letters!["yaral" "uncatalogued_type" "yaral:uncatalogued_type"];
                    if profile.says().language == "yaral"@ {
                        assert(why.name() =~= "yaral:uncatalogued_type"@);
                        assert forall|w: World, s: Scope| #[trigger] worth(w, made, s, zero_value(w, *self)) by {
                            lemma_open_worth(made, why, w, s);
                        }
                    }
                }
                return Some(made);
            }
            Self::Text | Self::Enum(_) => {
                let text = match self {
                    Self::Enum(names) if !names.is_empty() => names[0].as_str(),
                    _ => "",
                };
                let made = Term::text(text);
                proof! {
                    letters![""];
                    assert(""@ =~= Seq::<char>::empty());
                    assert forall|w: World, s: Scope| #[trigger] worth(w, made, s, zero_value(w, *self)) by {
                        lemma_text_worth(w, made, s, text@);
                    }
                }
                return Some(made);
            }
        };
        proof_decl! { let ghost says = of; }
        let made = Term::constant(of);
        proof! {
            assert forall|w: World, s: Scope| #[trigger] worth(w, made, s, zero_value(w, *self)) by {
                lemma_constant_worth(w, says, made, s);
            }
        }
        Some(made)
    }
}

/// A path as the query writes it, typed.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone)]
pub(super) struct Path {
    pub steps: Vec<Step>,
    pub zero: Zero,
    /// Whether the last field is a repeated one, not yet indexed.
    pub list: bool,
    /// For each step, whether it is a repeated field of which no element is
    /// picked by a place or by the key of a list of labels. A key of a map
    /// leaves each as it was: `steps` does not, as a column read in a copy of
    /// the event unnests nothing above a key.
    pub open: Vec<bool>,
    /// Whether it reads the `seconds` of a time. Where the event has the time as one
    /// value and no column of its seconds, they are that time's.
    pub timed: bool,
}

#[verus_verify]
impl Path {
    /// The column of the time that it reads the seconds of, if that is what it reads.
    #[verus_spec]
    pub(super) fn time(&self) -> Option<String> {
        let n = self.steps.len();
        // Behind a place or a key a reference is asked for what is before it.
        if self.timed && n > 0 && all_names(self.steps.as_slice()) {
            Some(written(slice_subrange(self.steps.as_slice(), 0, n - 1)))
        } else {
            None
        }
    }
}

impl Path {
    /// Whether a field of it is a repeated one, of which no element is picked.
    pub(super) fn repeats(&self) -> bool {
        let repeated = |s: &Step| matches!(s, Step::Field { repeated: true, .. });
        self.steps.iter().any(repeated)
    }
}

/// Whether each step is a field.
#[verus_verify]
fn all_names(steps: &[Step]) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= steps@.len(),
        decreases steps@.len() - i,
    ))]
    while i < steps.len() {
        if !matches!(steps[i], Step::Field { .. }) {
            return false;
        }
        i += 1;
    }
    true
}

/// The data source a path starts with, if it names one.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum Root {
    Event,
    Entity,
    Detection,
}

/// Which root a path reads, and the path below it.
#[verus_spec(r =>
    ensures
        meant(r.0) == named_root(raw@),
        r.1@ == below_root(raw@),
)]
#[cfg_attr(
    not(verus_keep_ghost),
    expect(clippy::collapsible_if, reason = "Verus takes no `let` in a condition")
)]
pub(super) fn root_of(raw: &[Raw]) -> (Root, &[Raw]) {
    proof_decl! {
        let ghost steps = raw@.map_values(|step: Raw| step_of(step));
    }
    proof! { assert(raw@.len() > 0 ==> steps[0] == step_of(raw@[0])); }
    if raw.len() > 1 {
        if let Raw::Name(n) = &raw[0] {
            let root = if n.as_str() == "udm" {
                Some(Root::Event)
            } else if n.as_str() == "graph" {
                Some(Root::Entity)
            } else if n.as_str() == "detection" {
                Some(Root::Detection)
            } else {
                None
            };
            if let Some(root) = root {
                let below = slice_subrange(raw, 1, raw.len());
                proof! { assert(below@ =~= raw@.skip(1)); }
                return (root, below);
            }
        }
    }
    (Root::Event, raw)
}

/// [`root_of`] for a path of a variable: where it names no root, it is read
/// from that of the variable's source.
#[verus_spec(r =>
    ensures
        meant(r.0) == source_root(*source, raw@),
        r.1@ == below_root(raw@),
)]
pub(super) fn root_in<'r>(source: &Source, raw: &'r [Raw]) -> (Root, &'r [Raw]) {
    let (named, below) = root_of(raw);
    if below.len() < raw.len() {
        return (named, below);
    }
    let root = match source {
        Source::Graph => Root::Entity,
        Source::Detections => Root::Detection,
        _ => Root::Event,
    };
    (root, below)
}

verus! {

/// The text of one that is there.
spec fn text_there(of: Option<&str>) -> Option<Text> {
    match of {
        Some(text) => Some(text@),
        None => None,
    }
}

/// The type that the schema gives what some steps read from a source's message.
pub(super) open spec fn typed_by_steps(root: super::meaning::asked::Root, raw: Seq<Raw>) -> Typing {
    typed_after(start(root), raw.map_values(|step: Raw| step_of(step)))
}

/// Whether some step is a key.
pub(super) open spec fn keyed(raw: Seq<Raw>) -> bool {
    exists|k: int| 0 <= k < raw.len() && (#[trigger] raw[k]) is Key
}

/// Whether a path is an enum to the lowering where the schema says so. What a
/// key gives is text to the lowering, whatever the schema says of the value.
pub(super) open spec fn enum_as(found: bool, typing: Typing, keyed: bool) -> bool {
    &&& found ==> typing is Enum
    &&& !keyed && typing is Enum ==> found
}

/// The type behind the steps and one more.
proof fn lemma_typed_push(of: Typing, steps: Seq<Meant>, step: Meant)
    ensures
        typed_after(of, steps.push(step)) == stepped(typed_after(of, steps), step).0,
    decreases steps.len(),
{
    let all = steps.push(step);
    if steps.len() == 0 {
        assert(all.skip(1) =~= Seq::<Meant>::empty());
        assert(typed_after(stepped(of, all[0]).0, all.skip(1)) == stepped(of, step).0);
    } else {
        assert(all.skip(1) =~= steps.skip(1).push(step));
        lemma_typed_push(stepped(of, steps[0]).0, steps.skip(1), step);
    }
}

/// The type and the keys of one more step of a path.
proof fn lemma_one_more_step(root: super::meaning::asked::Root, raw: Seq<Raw>, i: int)
    requires
        0 <= i < raw.len(),
    ensures
        typed_by_steps(root, raw.take(i + 1)) == stepped(
            typed_by_steps(root, raw.take(i)),
            step_of(raw[i]),
        ).0,
        keyed(raw.take(i + 1)) == (keyed(raw.take(i)) || raw[i] is Key),
{
    let to = |step: Raw| step_of(step);
    assert(raw.take(i + 1).map_values(to) =~= raw.take(i).map_values(to).push(step_of(raw[i])));
    lemma_typed_push(start(root), raw.take(i).map_values(to), step_of(raw[i]));
    assert(raw.take(i + 1)[i] == raw[i]);
    assert forall|k: int| 0 <= k < i implies raw.take(i + 1)[k] == #[trigger] raw.take(i)[k] by {}
    if keyed(raw.take(i)) {
        let k = choose|k: int| 0 <= k < i && (#[trigger] raw.take(i)[k]) is Key;
        assert(raw.take(i + 1)[k] is Key);
    }
    if keyed(raw.take(i + 1)) && !(raw[i] is Key) {
        let k = choose|k: int| 0 <= k < i + 1 && (#[trigger] raw.take(i + 1)[k]) is Key;
        assert(raw.take(i)[k] is Key);
    }
}

} // verus!

/// The catalogue's types along a path.
#[verus_spec(r =>
    ensures
        all_said(r.steps@) == walked(meant(root), raw@).steps,
        r.list == ends_repeated(all_said(r.steps@)),
        r.open@.len() == r.steps@.len(),
        enum_as(zero_of_enum(r.zero), typed_by_steps(meant(root), raw@), keyed(raw@)),
        zero_is_plain(r.zero) ==> is_plain(typed_by_steps(meant(root), raw@)),
        typed_as(r.steps@, r.zero, r.list, r.timed, meant(root), raw@),
)]
#[cfg_attr(
    not(verus_keep_ghost),
    expect(clippy::too_many_lines, reason = "one loop with its invariants")
)]
pub(super) fn walk(root: Root, raw: &[Raw]) -> Path {
    let mut current = start_at(root);
    let mut steps: Vec<Step> = Vec::new();
    let mut open: Vec<bool> = Vec::new();
    // Whether the value read is free text: a key of a map or of a label.
    let mut mapped = false;
    let mut timed = false;
    let mut i = 0;
    proof! {
        assert(all_said(steps@) =~= Seq::empty());
        assert(raw@.take(0).map_values(|step: Raw| step_of(step)) =~= Seq::<Meant>::empty());
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= raw@.len(),
            message_of(current) == walked(meant(root), raw@.take(i as int)).at,
            all_said(steps@) == walked(meant(root), raw@.take(i as int)).steps,
            open@.len() == steps@.len(),
            message_of(current) is Some ==> message_in(
                typed_by_steps(meant(root), raw@.take(i as int)),
            ) == message_of(current),
            enum_as(
                enum_at(current) && !mapped,
                typed_by_steps(meant(root), raw@.take(i as int)),
                keyed(raw@.take(i as int)),
            ),
            plain_at(current) && !mapped ==> is_plain(typed_by_steps(meant(root), raw@.take(i as int))),
            !keyed(raw@.take(i as int)) ==> !mapped && typing_of(current) == typed_by_steps(
                meant(root),
                raw@.take(i as int),
            ),
            timed && !keyed(raw@.take(i as int)) ==> of_a_time(
                meant(root),
                raw@.take(i as int).map_values(|step: Raw| step_of(step)),
            ),
        decreases raw@.len() - i,
    ))]
    while i < raw.len() {
        proof_decl! { let ghost before = all_said(steps@); }
        proof! { lemma_one_more_step(meant(root), raw@, i as int); }
        proof! {
            assert(raw@.take(i + 1).drop_last() =~= raw@.take(i as int));
            assert(all_said(steps@).len() == steps@.len());
        }
        match &raw[i] {
            Raw::Name(name) => {
                mapped = false;
                timed = i > 0 && is_time(current) && name.as_str() == "seconds";
                let (repeated, next) = field_of(current, name.as_str());
                proof! { lemma_member(typing_of(current), name@); }
                open.push(repeated);
                push_step(
                    &mut steps,
                    Step::Field {
                        name: name.clone(),
                        repeated,
                    },
                );
                current = next;
            }
            Raw::Key(key) => {
                timed = false;
                let label = has_field(current, "key")
                    && repeats_last(steps.as_slice())
                    && has_field(current, "value");
                if label {
                    let (_, value) = field_of(current, "value");
                    proof! { lemma_member(typing_of(current), "value"@); }
                    consume(&mut steps);
                    picked(&mut open);
                    push_step(&mut steps, Step::Label(key.clone()));
                    current = value;
                } else {
                    push_step(&mut steps, Step::Key(key.clone()));
                    current = nowhere();
                }
                open.push(false);
                // A map access gives the first value of its key in all the
                // entries, so no list above it is unnested.
                unrepeat(&mut steps);
                mapped = true;
            }
            Raw::Number(n) => {
                timed = false;
                consume(&mut steps);
                picked(&mut open);
                push_step(&mut steps, Step::Index(*n));
                open.push(false);
            }
        }
        proof! { assert(all_said(steps@).len() == steps@.len()); }
        proof! {
            if timed && !keyed(raw@.take(i + 1)) {
                let under = raw@.take(i + 1).map_values(|step: Raw| step_of(step));
                assert(under.drop_last() =~= raw@.take(i as int).map_values(|step: Raw| step_of(step)));
                assert(under.last() == step_of(raw@[i as int]));
            }
        }
        i += 1;
    }
    proof! {
        assert(raw@.take(i as int) =~= raw@);
        let under = raw@.map_values(|step: Raw| step_of(step));
        if names_only(under) {
            assert forall|k: int| 0 <= k < raw@.len() implies !((#[trigger] raw@[k]) is Key) by {
                assert(under[k] is Name);
            }
        }
    }
    let list = repeats_last(steps.as_slice());
    let zero = zero_at(current, mapped);
    Path {
        steps,
        zero,
        list,
        open,
        timed,
    }
}

/// The last field's elements are picked one of.
#[verus_spec(
    ensures
        old(open)@.len() == 0 ==> final(open)@ == old(open)@,
        old(open)@.len() > 0 ==> final(open)@ == old(open)@.update(old(open)@.len() - 1, false),
)]
fn picked(open: &mut Vec<bool>) {
    let n = open.len();
    if n > 0 {
        open.set(n - 1, false);
    }
}

/// One more step.
#[verus_spec(
    ensures
        all_said(final(steps)@) == all_said(old(steps)@).push(said(step)),
)]
fn push_step(steps: &mut Vec<Step>, step: Step) {
    steps.push(step);
    proof! { assert(all_said(steps@) =~= all_said(old(steps)@).push(said(step))); }
}

/// Whether the last step is a repeated field of which no element is picked.
#[verus_spec(r =>
    ensures
        r == ends_repeated(all_said(steps@)),
)]
fn repeats_last(steps: &[Step]) -> bool {
    let n = steps.len();
    n > 0 && matches!(steps[n - 1], Step::Field { repeated: true, .. })
}

/// No element of one step is unnested.
#[verus_spec(
    requires
        at < old(steps)@.len(),
    ensures
        all_said(final(steps)@) == all_said(old(steps)@).update(
            at as int,
            not_unnested(said(old(steps)@[at as int])),
        ),
)]
fn pick(steps: &mut Vec<Step>, at: usize) {
    if let Step::Field { name, .. } = &steps[at] {
        let name = name.clone();
        steps.set(
            at,
            Step::Field {
                name,
                repeated: false,
            },
        );
    }
    proof! {
        assert(all_said(steps@) =~= all_said(old(steps)@).update(
            at as int,
            not_unnested(said(old(steps)@[at as int])),
        ));
    }
}

/// The last field's elements are picked one of: it is no longer unnested.
#[verus_spec(
    ensures
        all_said(final(steps)@) == consumed(all_said(old(steps)@)),
)]
fn consume(steps: &mut Vec<Step>) {
    let n = steps.len();
    if n > 0 {
        pick(steps, n - 1);
    }
}

/// No field is unnested.
#[verus_spec(
    ensures
        all_said(final(steps)@) == all_said(old(steps)@).map_values(|step: Said| not_unnested(step)),
)]
fn unrepeat(steps: &mut Vec<Step>) {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= steps@.len(),
            steps@.len() == old(steps)@.len(),
            forall|k: int| 0 <= k < i ==> (#[trigger] all_said(steps@)[k]) == not_unnested(all_said(old(steps)@)[k]),
            forall|k: int| i <= k < steps@.len() ==> (#[trigger] all_said(steps@)[k]) == all_said(old(steps)@)[k],
        decreases steps@.len() - i,
    ))]
    while i < steps.len() {
        proof_decl! { let ghost before = all_said(steps@); }
        proof! { assert(before[i as int] == said(steps@[i as int])); }
        pick(steps, i);
        proof! {
            assert(all_said(steps@).len() == before.len());
            assert forall|k: int| 0 <= k < i + 1 implies (#[trigger] all_said(steps@)[k]) == not_unnested(all_said(old(steps)@)[k]) by {
                assert(before[i as int] == all_said(old(steps)@)[i as int]);
                if k < i {
                    assert(all_said(steps@)[k] == before[k]);
                }
            }
            assert forall|k: int| i + 1 <= k < steps@.len() implies (#[trigger] all_said(steps@)[k]) == all_said(old(steps)@)[k] by {
                assert(all_said(steps@)[k] == before[k]);
            }
        }
        i += 1;
    }
    proof! {
        assert(all_said(steps@) =~= all_said(old(steps)@).map_values(|step: Said| not_unnested(step)));
    }
}

/// A key with its `"` and `\` escaped, behind a text.
#[verus_spec(
    ensures
        final(out)@ == old(out)@ + escaped(key@),
)]
fn escape(out: &mut String, key: &str) {
    let n = key.unicode_len();
    let mut i = 0;
    proof! { assert(out@ =~= old(out)@ + escaped(key@.take(0))); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n == key@.len(),
            i <= n,
            out@ == old(out)@ + escaped(key@.take(i as int)),
        decreases n - i,
    ))]
    while i < n {
        let c = key.get_char(i);
        if c == '"' || c == '\\' {
            out.push('\\');
        }
        out.push(c);
        proof! {
            assert(key@.take(i + 1).drop_last() =~= key@.take(i as int));
            assert(out@ =~= old(out)@ + escaped(key@.take(i + 1)));
        }
        i += 1;
    }
    proof! { assert(key@.take(n as int) =~= key@); }
}

/// The path as a column's name, a different one for each path: a key's `"` and
/// `\` are escaped.
#[verus_spec(r =>
    ensures
        r@ == written_as(all_said(steps@)),
)]
pub(super) fn written(steps: &[Step]) -> String {
    let mut out = String::new();
    let mut i = 0;
    proof! { assert(all_said(steps@).take(0) =~= Seq::empty()); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= steps@.len(),
            out@ == written_as(all_said(steps@).take(i as int)),
        decreases steps@.len() - i,
    ))]
    while i < steps.len() {
        proof_decl! {
            let ghost before = out@;
            let ghost all = all_said(steps@);
        }
        proof! {
            assert(all.take(i + 1).drop_last() =~= all.take(i as int));
            assert(all.take(i + 1).last() == said(steps@[i as int]));
        }
        match &steps[i] {
            Step::Field { name, .. } => {
                if !out.is_empty() {
                    out.push('.');
                }
                out.push_str(name.as_str());
            }
            Step::Index(n) => {
                out.push('[');
                out.push_str(number(*n).as_str());
                out.push(']');
            }
            Step::Label(key) | Step::Key(key) => {
                out.push('[');
                out.push('"');
                escape(&mut out, key.as_str());
                out.push('"');
                out.push(']');
            }
        }
        proof! { assert(out@ =~= with_step(before, said(steps@[i as int]))); }
        i += 1;
    }
    proof! { assert(all_said(steps@).take(i as int) =~= all_said(steps@)); }
    out
}

/// A column's name up to its first key, without the places in it: the path of
/// the map or the repeated field that it is a part of.
pub(super) fn without_places(name: &str) -> String {
    let path = name.split("[\"").next().unwrap_or_default();
    let mut names = path.split('[');
    let mut out = names.next().unwrap_or_default().to_owned();
    for rest in names {
        out.push_str(rest.split_once(']').map_or("", |(_, after)| after));
    }
    out
}

#[verus_verify]
fn call(name: &str, args: Vec<Term>) -> Term {
    Term::call(name, args)
}

#[verus_spec(r =>
    ensures
        plainly(r.formal()),
        forall|w: World, s: Scope| #[trigger] worth(w, r, s, Value::List(Seq::empty())),
)]
fn empty_list() -> Term {
    let r = plain_call("list", Vec::new());
    proof! {
        letters!["list"];
        assert(made_call(r, means::Function::List, Seq::empty()));
        assert forall|w: World, s: Scope| #[trigger] worth(w, r, s, Value::List(Seq::empty())) by {
            lemma_nothing(w, r, s);
        }
    }
    r
}

/// Three texts, one behind the other.
#[verus_spec(r =>
    ensures
        r@ == a@ + b@ + c@,
)]
fn glued(a: &str, b: &str, c: &str) -> String {
    let mut out = a.to_owned();
    out.push_str(b);
    out.push_str(c);
    out
}

/// `get`, one step at a time.
// unproved(pending #5246)
#[verus_verify]
pub(super) fn step_into(base: Term, step: &Step, at: ByteSpan) -> Term {
    match step {
        Step::Field { name, .. } => got(base, Term::text(name), at),
        // As a list: a column with one message is that message, of which `get`
        // of a number would read a key.
        Step::Index(n) => {
            let all = call("list_concat", vec![base]).at(at, &[]);
            got(all, Term::constant(Constant::Int(*n)), at)
        }
        // "Map access refers to multiple values" under a repeated field, and
        // "will deterministic return the first value".
        Step::Key(key) => {
            let all = call("list_concat", vec![got(base, Term::text(key), at)]).at(at, &[]);
            got(all, Term::constant(Constant::Int(0)), at)
        }
        Step::Label(key) => {
            let entry = Term::element("$label");
            let is_key = Predicate::test(
                got(entry, Term::text("key"), at),
                crate::form::Op::Eq(None),
                vec![Term::text(key)],
                Truth::False,
            )
            .at(at, &[]);
            let entries = call("list_filter", vec![base])
                .with("as", "$label")
                .with("where", is_key)
                .at(at, &[]);
            got(
                got(entries, Term::text("value"), at),
                Term::constant(Constant::Int(0)),
                at,
            )
        }
    }
}

/// What a key of a value has.
#[verus_verify]
fn got(base: Term, key: Term, at: ByteSpan) -> Term {
    call("get", vec![base, key]).at(at, &[])
}

/// A value, or an empty list where there is none.
#[verus_spec(r =>
    ensures
        plainly(r.formal()),
        forall|w: World, s: Scope, v: Value| #[trigger] worth(w, value, s, v) ==> worth(w, r, s, or_none(v)),
)]
fn or_empty(value: Term, at: ByteSpan) -> Term {
    proof_decl! { let ghost given = value; }
    let none = empty_list();
    proof_decl! { let ghost nothing = none; }
    let made = or_else(value, none);
    proof_decl! { let ghost bare = made; }
    let r = made.at(at, &[]);
    proof! {
        assert forall|w: World, s: Scope, v: Value| #[trigger] worth(w, given, s, v) implies worth(w, r, s, or_none(v)) by {
            assert(worth(w, nothing, s, Value::List(Seq::empty())));
            lemma_placed_worth(w, r, bare, s, or_none(v));
        }
    }
    r
}

/// The value of `steps` read from a column that holds an element, or from the
/// event's own columns.
///
/// Only a path of fields is proved: what a place and a key read is pending (#5246).
#[verus_spec(r =>
    ensures
        all_fields(steps@) ==> plainly(r.formal()) && forall|w: World, s: Scope|
            #![trigger worth(w, r, s, cell_of(s, column_read(text_there(element), all_said(steps@))))]
            worth(w, r, s, cell_of(s, column_read(text_there(element), all_said(steps@)))),
)]
fn value_of(element: Option<&str>, steps: &[Step], at: ByteSpan) -> Term {
    let mut plain = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            plain <= steps@.len(),
        decreases steps@.len() - plain,
    ))]
    while plain < steps.len() && matches!(steps[plain], Step::Field { .. }) {
        plain += 1;
    }
    let name = written(slice_subrange(steps, 0, plain));
    let column = match element {
        Some(element) if name.is_empty() => element.to_owned(),
        Some(element) => glued(element, ".", name.as_str()),
        None => name,
    };
    let made = Term::field(&column, None);
    proof_decl! { let ghost bare = made; }
    let mut value = made.at(at, &[]);
    proof! {
        if all_fields(steps@) {
            assert(plain == steps@.len());
            assert(steps@.subrange(0, plain as int) =~= steps@);
            assert(column@ == column_read(text_there(element), all_said(steps@)));
            assert forall|w: World, s: Scope|
                #![trigger worth(w, value, s, cell_of(s, column@))]
                worth(w, value, s, cell_of(s, column@)) by {
                lemma_plain_gives(w, means::Term::Field(column@, None), s, cell_of(s, column@));
                assert(worth(w, bare, s, cell_of(s, column@)));
                lemma_placed_worth(w, value, bare, s, cell_of(s, column@));
            }
        }
    }
    proof_decl! { let ghost read = value; }
    let mut i = plain;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= steps@.len(),
            i == plain ==> value == read,
            plain <= i,
        decreases steps@.len() - i,
    ))]
    while i < steps.len() {
        value = step_into(value, &steps[i], at);
        i += 1;
    }
    value
}

/// A value, or where there is none the whole seconds of the time that it is of. A time
/// that is a number is taken as seconds.
#[verus_verify]
fn or_seconds(value: Term, time: Term, at: ByteSpan) -> Term {
    let time = as_a(time, Kind::Time, Some(Duration::seconds(1))).at(at, &[]);
    let seconds = count(time, Duration::seconds(1), Fraction::Floor).at(at, &[]);
    call("coalesce", vec![value, seconds]).at(at, &[])
}

/// [`value_of`] for the steps behind a path's last list: of the `seconds` of a
/// time (`timed`), also that time's.
#[verus_spec(r =>
    ensures
        all_fields(steps@) && !timed ==> plainly(r.formal()) && forall|w: World, s: Scope|
            #![trigger worth(w, r, s, cell_of(s, column_read(text_there(element), all_said(steps@))))]
            worth(w, r, s, cell_of(s, column_read(text_there(element), all_said(steps@)))),
)]
fn value_behind(element: Option<&str>, steps: &[Step], timed: bool, at: ByteSpan) -> Term {
    let value = value_of(element, steps, at);
    if !timed || steps.is_empty() {
        return value;
    }
    let time = value_of(element, slice_subrange(steps, 0, steps.len() - 1), at);
    or_seconds(value, time, at)
}

/// The same behind a value: each step into it, one behind the other.
// unproved(pending #5246)
#[verus_verify]
pub(super) fn steps_into(base: Term, steps: &[Step], timed: bool, at: ByteSpan) -> Term {
    let mut value = base;
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= steps@.len(),
        decreases steps@.len() - i,
    ))]
    while i < steps.len() {
        let time = if timed && i + 1 == steps.len() {
            Some(value.again())
        } else {
            None
        };
        value = step_into(value, &steps[i], at);
        if let Some(time) = time {
            value = or_seconds(value, time, at);
        }
        i += 1;
    }
    value
}

/// What the event itself has of a path, before anything is unnested: of a field below a
/// repeated one, the value of each element that has it.
// unproved(pending #5246)
fn of_event(path: &Path, at: ByteSpan) -> Term {
    let repeated = |s: &Step| matches!(s, Step::Field { repeated: true, .. });
    let split = path
        .steps
        .iter()
        .rposition(repeated)
        .filter(|_| path.timed)
        .and_then(|last| path.steps.split_at_checked(last + 1));
    let Some((lists, rest)) = split else {
        return value_behind(None, &path.steps, path.timed, at);
    };
    let all = call("coalesce", vec![value_of(None, lists, at), empty_list()]).at(at, &[]);
    let element = Term::element("$value").at(at, &[]);
    call("list_map", vec![all])
        .with("as", "$value")
        .with("do", steps_into(element, rest, true, at))
        .at(at, &[])
}

/// The text of one that is there.
#[verus_spec(r =>
    ensures
        r is Some == of is Some,
        r matches Some(text) ==> text@ == of->0@,
)]
fn as_text(of: Option<&String>) -> Option<&str> {
    match of {
        Some(text) => Some(text.as_str()),
        None => None,
    }
}

/// Where an input's rows come from.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) enum Source {
    Events,
    /// The entity graph, a table whose rows hold for an interval.
    Graph,
    Detections,
    /// A data table, by its name.
    Table(String),
    /// A named stage of a multi-stage query.
    Stage(String),
}

/// The columns set before the unnesting at one depth, and the list columns
/// unnested after them.
type Level = (Vec<(String, Term)>, Vec<(String, String)>);

/// The columns once more.
#[verus_spec(r =>
    ensures
        each_pair(r@) == each_pair(of@),
        r@.len() == of@.len(),
)]
fn copied(of: &[(String, Term)]) -> Vec<(String, Term)> {
    let mut out: Vec<(String, Term)> = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            out@.len() == i,
            forall|k: int| 0 <= k < i ==> pair(#[trigger] out@[k]) == pair(of@[k]),
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        let (name, term) = &of[i];
        out.push((name.clone(), term.again()));
        i += 1;
    }
    proof! { assert(each_pair(out@)->List_0 =~= each_pair(of@)->List_0); }
    out
}

/// The columns of one event variable, and how its source gets them.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
pub(super) struct Input {
    pub var: String,
    /// What its columns are named by above a join. A bare field has no variable.
    pub shown: String,
    pub source: Source,
    /// Where the query first names it.
    pub at: ByteSpan,
    /// What is set and unnested at each depth.
    pub(super) depths: Vec<Level>,
    /// The paths the reference has to carry.
    pub table: Names,
    /// The columns with a zero value, and that value.
    pub zeros: Vec<(String, Term)>,
}

/// The repeated levels of a path read under `any` or `all`.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
pub(super) struct Quantified {
    /// Each level's list, and the name of its element.
    pub levels: Vec<(Term, String)>,
    pub leaf: Term,
    pub zero: Zero,
}

#[verus_verify]
impl Input {
    #[rustfmt::skip]
    verus! {

/// Whether a column is set at one of the depths.
pub(super) open spec fn sets(self, name: Seq<char>) -> bool {
    exists|d: int, k: int|
        0 <= d < self.depths@.len() && 0 <= k < self.depths@[d].0@.len() && (
        #[trigger] self.depths@[d].0@[k]).0@ == name
}

/// Whether nothing is unnested, so every column is set in the event's own row.
pub(super) open spec fn unnests_nothing(self) -> bool {
    &&& self.depths@.len() > 0
    &&& forall|d: int| 0 <= d < self.depths@.len() ==> (#[trigger] self.depths@[d]).1@.len() == 0
    &&& forall|d: int| 0 < d < self.depths@.len() ==> (#[trigger] self.depths@[d]).0@.len() == 0
}

/// Whether each column that is set before anything is unnested has the value of the
/// paths that are read from it ([`set_right`]).
pub(super) open spec fn right(self) -> bool {
    self.depths@.len() > 0 ==> forall|j: int|
        0 <= j < self.depths@[0].0@.len() ==> set_right(
            self.source,
            (#[trigger] self.depths@[0].0@[j]).0@,
            self.depths@[0].0@[j].1,
        )
}

/// Whether what is set before anything is unnested is what it was, or nothing yet.
pub(super) open spec fn stays_right(self, was: Self) -> bool {
    &&& self.source == was.source
    &&& self.depths@.len() == 0 || self.depths@[0].0@.len() == 0 || (was.depths@.len() > 0
        && self.depths@[0].0@ == was.depths@[0].0@)
}

/// Whether it is the input it was, with every column it had.
pub(super) open spec fn keeps(self, was: Self) -> bool {
    &&& self.var == was.var
    &&& self.shown == was.shown
    &&& self.source == was.source
    &&& self.at == was.at
    &&& self.table == was.table
    &&& forall|name: Seq<char>| #[trigger] was.sets(name) ==> self.sets(name)
}

} // verus!

    // unproved(no-decision): it sets the members
    pub(super) fn new(var: &str, source: Source, at: ByteSpan) -> Self {
        Self {
            var: var.to_owned(),
            shown: if var.is_empty() { "events" } else { var }.to_owned(),
            source,
            at,
            depths: vec![(Vec::new(), Vec::new())],
            table: Names::default(),
            zeros: Vec::new(),
        }
    }

    /// Room for a depth.
    #[verus_spec(
        ensures
            depth < final(self).depths@.len(),
            final(self).keeps(*old(self)),
            final(self).stays_right(*old(self)),
    )]
    fn deepen(&mut self, depth: usize) {
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                self.keeps(*old(self)),
                self.stays_right(*old(self)),
            decreases depth + 1 - self.depths@.len(),
        ))]
        while self.depths.len() <= depth {
            proof_decl! { let ghost before = *self; }
            self.depths.push((Vec::new(), Vec::new()));
            proof! {
                assert(before.depths@.len() > 0 ==> self.depths@[0] == before.depths@[0]);
                assert(self.stays_right(before));
                assert forall|name: Seq<char>| #[trigger] before.sets(name) implies self.sets(name) by {
                    let (d, k) = choose|d: int, k: int|
                        0 <= d < before.depths@.len() && 0 <= k < before.depths@[d].0@.len()
                            && (#[trigger] before.depths@[d].0@[k]).0@ == name;
                    assert(self.depths@[d].0@[k].0@ == name);
                }
            }
        }
    }

    #[verus_spec(
        ensures
            final(self).sets(name@),
            final(self).keeps(*old(self)),
            old(self).right() && (depth == 0 ==> set_right(old(self).source, name@, term)) ==> final(self).right(),
    )]
    fn set(&mut self, depth: usize, name: &str, term: Term) {
        self.deepen(depth);
        proof! { assert(old(self).right() ==> self.right()); }
        // The first term of a name at a depth stays.
        let mut k = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                k <= self.depths@[depth as int].0@.len(),
                depth < self.depths@.len(),
                self.keeps(*old(self)),
                old(self).right() ==> self.right(),
            decreases self.depths@[depth as int].0@.len() - k,
        ))]
        while k < self.depths[depth].0.len() {
            if self.depths[depth].0[k].0.as_str() == name {
                proof! { assert(self.depths@[depth as int].0@[k as int].0@ == name@); }
                return;
            }
            k += 1;
        }
        proof_decl! { let ghost before = *self; }
        proof_decl! { let ghost made = term; }
        self.depths[depth].0.push((name.to_owned(), term));
        proof! {
            if old(self).right() && (depth == 0 ==> set_right(old(self).source, name@, made)) {
                assert forall|j: int| 0 <= j < self.depths@[0].0@.len() implies set_right(
                    self.source, (#[trigger] self.depths@[0].0@[j]).0@, self.depths@[0].0@[j].1) by {
                    if j < before.depths@[0].0@.len() {
                        assert(self.depths@[0].0@[j] == before.depths@[0].0@[j]);
                    }
                }
            }
            let d = depth as int;
            let n = before.depths@[d].0@.len() as int;
            assert(self.depths@[d].0@[n].0@ == name@);
            assert forall|other: Seq<char>| #[trigger] before.sets(other) implies self.sets(other) by {
                let (e, j) = choose|e: int, j: int|
                    0 <= e < before.depths@.len() && 0 <= j < before.depths@[e].0@.len()
                        && (#[trigger] before.depths@[e].0@[j]).0@ == other;
                assert(self.depths@[e].0@[j].0@ == other);
            }
        }
    }

    #[verus_spec(
        ensures
            final(self).keeps(*old(self)),
            final(self).stays_right(*old(self)),
    )]
    fn unnest(&mut self, depth: usize, list: &str, element: &str) {
        self.deepen(depth);
        let mut k = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                k <= self.depths@[depth as int].1@.len(),
                depth < self.depths@.len(),
                self.keeps(*old(self)),
                self.stays_right(*old(self)),
            decreases self.depths@[depth as int].1@.len() - k,
        ))]
        while k < self.depths[depth].1.len() {
            if self.depths[depth].1[k].0.as_str() == list {
                return;
            }
            k += 1;
        }
        proof_decl! { let ghost before = *self; }
        self.depths[depth]
            .1
            .push((list.to_owned(), element.to_owned()));
        proof! {
            assert(self.depths@[0].0@ == before.depths@[0].0@);
            assert(self.stays_right(before));
            assert forall|other: Seq<char>| #[trigger] before.sets(other) implies self.sets(other) by {
                let (e, j) = choose|e: int, j: int|
                    0 <= e < before.depths@.len() && 0 <= j < before.depths@[e].0@.len()
                        && (#[trigger] before.depths@[e].0@[j]).0@ == other;
                assert(self.depths@[e].0@[j].0@ == other);
            }
        }
    }

    /// A column of this input, once the zero values and the unnesting of
    /// `path` are in place. `whole` keeps the last field's list as one value.
    #[verus_spec(r =>
        ensures
            r@ == read_name(all_said(path.steps@), whole),
            final(self).sets(r@),
            final(self).keeps(*old(self)),
            forall|raw: Seq<Raw>| #[trigger]
                typed_as(path.steps@, path.zero, path.list, path.timed, own_root(old(self).source), raw)
                    && reader_steps(raw.map_values(|step: Raw| step_of(step)))
                    && is_message(old(self).source) && profile.says().language == "yaral"@
                    && old(self).right() ==> final(self).right(),
    )]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(clippy::too_many_lines, reason = "one loop with its invariants")
    )]
    pub(super) fn read(
        &mut self,
        profile: &Profile,
        path: &Path,
        whole: bool,
        at: ByteSpan,
    ) -> String {
        proof_decl! { let ghost all = all_said(path.steps@); }
        let mut element: Option<String> = None;
        let mut depth = 0;
        let mut from = 0;
        let len = path.steps.len();
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                all == all_said(path.steps@),
                len == path.steps@.len(),
                from <= i <= len,
                depth <= i,
                element is Some <==> from > 0,
                element matches Some(e) ==> e@ == "$element."@ + written_as(all.take(from as int)),
                from > 0 ==> ends_repeated(all.take(from as int)) && !(whole && from == len),
                i == len && !whole && ends_repeated(all) ==> from == len,
                self.keeps(*old(self)),
                element is None ==> depth == 0,
                element is Some ==> depth > 0,
                old(self).right() && is_message(old(self).source) && (exists|raw: Seq<Raw>| #[trigger]
                    typed_as(path.steps@, path.zero, path.list, path.timed, own_root(old(self).source), raw)
                        && reader_steps(raw.map_values(|step: Raw| step_of(step)))) ==> self.right(),
            decreases len - i,
        ))]
        while i < len {
            proof! {
                assert(all[i as int] == said(path.steps@[i as int]));
                assert(all.take(i + 1).last() == all[i as int]);
                assert(i + 1 == len ==> all.take(i + 1) =~= all);
            }
            let repeated = matches!(path.steps[i], Step::Field { repeated: true, .. });
            if repeated && !(whole && i + 1 == len) {
                let shown = written(slice_subrange(path.steps.as_slice(), 0, i + 1));
                proof! {
                    assert(all_said(path.steps@.subrange(0, i + 1)) =~= all.take(i + 1));
                }
                let column = if element.is_none() {
                    shown.as_str().to_owned()
                } else {
                    glued("$list.", shown.as_str(), "")
                };
                let part = slice_subrange(path.steps.as_slice(), from, i + 1);
                let value = value_of(as_text(element.as_ref()), part, at);
                proof_decl! { let ghost found = value; }
                let value = or_empty(value, at);
                proof! {
                    assert forall|raw: Seq<Raw>| depth == 0 && #[trigger]
                        typed_as(path.steps@, path.zero, path.list, path.timed, own_root(old(self).source), raw)
                            && reader_steps(raw.map_values(|step: Raw| step_of(step)))
                        implies set_right(self.source, column@, value) by {
                        assert(part@ =~= path.steps@.subrange(0, i + 1));
                        assert(from == 0);
                        assert(all_said(part@) =~= all.take(i + 1));
                        assert(part@ =~= path.steps@.take(i + 1));
                        assert forall|w: World, s: Scope| all_fields(path.steps@.take(i + 1)) implies #[trigger]
                            worth(w, value, s, or_none(cell_of(s, written_as(all_said(path.steps@).take(i + 1))))) by {
                            assert(worth(w, found, s, cell_of(s, column_read(None, all_said(part@)))));
                        }
                        lemma_list_set(self.source, path.steps@, raw, i as int, value);
                    }
                }
                self.set(depth, column.as_str(), value);
                let made = glued("$element.", shown.as_str(), "");
                proof! {
                    reveal_strlit("");
                    assert(shown@ == written_as(all.take(i + 1)));
                    assert(made@ =~= "$element."@ + written_as(all.take(i + 1)));
                }
                self.unnest(depth, column.as_str(), made.as_str());
                element = Some(made);
                depth += 1;
                from = i + 1;
            }
            i += 1;
        }
        let rest = slice_subrange(path.steps.as_slice(), from, len);
        proof! {
            assert(from == len ==> all.take(from as int) =~= all);
            assert(!whole && ends_repeated(all) ==> from == len);
            reveal_strlit("$element.");
        }
        let last = rest.is_empty() && element.is_some();
        let name = if last {
            match &element {
                Some(element) => element.as_str().to_owned(),
                None => written(path.steps.as_slice()),
            }
        } else {
            written(path.steps.as_slice())
        };
        let value = if last {
            Term::field(name.as_str(), None).at(at, &[])
        } else {
            value_behind(as_text(element.as_ref()), rest, path.timed, at)
        };
        proof_decl! { let ghost read = value; }
        proof! { assert(name@ == read_name(all, whole)); }
        // A data table is not the UDM schema: its rows have their columns, so
        // nothing is filled in.
        let zero = if matches!(self.source, Source::Table(_)) {
            None
        } else if whole && path.list {
            Some(empty_list())
        } else {
            path.zero.term(profile)
        };
        proof_decl! {
            let ghost filler = zero;
            let ghost list = whole && path.list;
        }
        proof! {
            if profile.says().language == "yaral"@ {
                assert forall|w: World, s: Scope| filler is Some implies #[trigger] worth(
                    w, filler->0, s, stand_in(w, list, path.zero)) by {
                    if list {
                        assert(worth(w, filler->0, s, Value::List(Seq::empty())));
                    } else {
                        assert(worth(w, filler->0, s, zero_value(w, path.zero)));
                    }
                }
            }
        }
        let value = match zero {
            Some(zero) => {
                proof_decl! { let ghost before = *self; }
                self.zeros.push((name.as_str().to_owned(), zero.again()));
                proof! {
                    assert forall|other: Seq<char>| #[trigger] before.sets(other) implies self.sets(other) by {
                        let (e, j) = choose|e: int, j: int|
                            0 <= e < before.depths@.len() && 0 <= j < before.depths@[e].0@.len()
                                && (#[trigger] before.depths@[e].0@[j]).0@ == other;
                        assert(self.depths@[e].0@[j].0@ == other);
                    }
                }
                let made = or_else(value, zero);
                proof_decl! { let ghost bare = made; }
                let value = made.at(at, &[]);
                proof! {
                    assert forall|w: World, s: Scope, v: Value| #[trigger] worth(w, bare, s, v) implies worth(w, value, s, v) by {
                        lemma_placed_worth(w, value, bare, s, v);
                    }
                }
                value
            }
            None => value,
        };
        proof! {
            assert forall|raw: Seq<Raw>| depth == 0 && is_message(self.source) && profile.says().language == "yaral"@ && #[trigger]
                typed_as(path.steps@, path.zero, path.list, path.timed, own_root(old(self).source), raw)
                    && reader_steps(raw.map_values(|step: Raw| step_of(step)))
                implies set_right(self.source, name@, value) by {
                assert(rest@ =~= path.steps@);
                assert(path.list ==> whole);
                assert forall|w: World, s: Scope| all_fields(path.steps@) && !path.timed implies #[trigger]
                    worth(w, value, s, filled(w, path.list, path.zero, cell_of(s, written_as(all)))) by {
                    let cell = cell_of(s, column_read(None, all));
                    assert(worth(w, read, s, cell));
                    if let Some(z) = filler {
                        let none = stand_in(w, list, path.zero);
                        assert(worth(w, z, s, none));
                        assert(worth(w, value, s, if cell is Missing { none } else { cell }));
                    }
                }
                lemma_value_set(self.source, path.steps@, path.zero, raw, path.list, path.timed, value);
            }
        }
        self.set(depth, name.as_str(), value);
        name
    }
}

impl Input {
    /// The column of a map or a repeated field in the event itself, before
    /// anything is unnested: of a field below a repeated one, all its values.
    /// A map that is not there is left as it is.
    pub(super) fn whole(&mut self, path: &Path, at: ByteSpan) -> String {
        let name = format!("$whole.{}", written(&path.steps));
        let mut value = of_event(path, at);
        if path.repeats() {
            value = call("coalesce", vec![value, empty_list()]).at(at, &[]);
        }
        self.set(0, &name, value);
        name
    }

    /// The entity graph is asked for the column that `steps` read from it, which
    /// is the one of the fields before the first step that is no field: a
    /// repeated field's elements and what is below them are read from it.
    #[verus_verify]
    #[verus_spec(
        ensures
            final(self).var == old(self).var,
            final(self).shown == old(self).shown,
            final(self).source == old(self).source,
            final(self).depths == old(self).depths,
            !(old(self).source is Graph) ==> *final(self) == *old(self),
    )]
    fn ask_graph(&mut self, steps: &[Step]) {
        if matches!(self.source, Source::Graph) {
            let mut plain = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    plain <= steps@.len(),
                decreases steps@.len() - plain,
            ))]
            while plain < steps.len() && matches!(steps[plain], Step::Field { .. }) {
                plain += 1;
            }
            self.table.insert(written(slice_subrange(steps, 0, plain)));
        }
    }

    /// The column of the outermost list of a path, before anything is unnested: the
    /// one that [`Self::quantified`] reads. Nothing where no field of it is repeated.
    #[verus_verify]
    #[verus_spec(r =>
        ensures
            input_grows(*old(self), *final(self)),
    )]
    pub(super) fn outer(&mut self, path: &Path, at: ByteSpan) -> Option<String> {
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= path.steps@.len(),
            decreases path.steps@.len() - i,
        ))]
        while i < path.steps.len() && !matches!(path.steps[i], Step::Field { repeated: true, .. }) {
            i += 1;
        }
        if i >= path.steps.len() {
            return None;
        }
        let part = slice_subrange(path.steps.as_slice(), 0, i + 1);
        self.ask_graph(part);
        let shown = written(part);
        let value = call("coalesce", vec![value_of(None, part, at), empty_list()]);
        self.zeros.push((shown.clone(), empty_list()));
        proof_decl! { let ghost zeroed = *self; }
        self.set(0, shown.as_str(), value.at(at, &[]));
        proof! {
            assert(zeroed.depths == old(self).depths);
            assert forall|name: Seq<char>| #[trigger] has(*old(self), name) implies has(*self, name) by {
                if !(self.source is Stage) {
                    let (d, k) = choose|d: int, k: int|
                        0 <= d < old(self).depths@.len() && 0 <= k < old(self).depths@[d].0@.len()
                            && (#[trigger] old(self).depths@[d].0@[k]).0@ == name;
                    assert(zeroed.depths@[d].0@[k].0@ == name);
                    assert(zeroed.sets(name));
                }
            }
        }
        Some(shown)
    }

    /// The column of the list that a function of arrays takes for a field below
    /// a repeated one: one value for each element of the event's own lists, with
    /// the zero value where an element lacks the field. A place or a key below
    /// the last repeated field picks within each element. Nothing where no
    /// repeated field stands above the last one, or where a place or a key sits
    /// between two repeated fields.
    // unproved(pending #5246)
    pub(super) fn values_below(
        &mut self,
        profile: &Profile,
        path: &Path,
        at: ByteSpan,
    ) -> Option<String> {
        let first = path.open.iter().position(|open| *open)?;
        let innermost = path.open.iter().rposition(|open| *open)?;
        let (above, below) = path.steps.split_at_checked(first + 1)?;
        let (levels, rest) = below.split_at_checked(innermost - first)?;
        if below.is_empty() || !levels.iter().all(|s| matches!(s, Step::Field { .. })) {
            return None;
        }
        self.ask_graph(above);
        let mut list = call("coalesce", vec![value_of(None, above, at), empty_list()]).at(at, &[]);
        // `get` of a list reads each element, and gives one list.
        for step in levels {
            list = step_into(list, step, at);
        }
        if !levels.is_empty() {
            list = call("coalesce", vec![list, empty_list()]).at(at, &[]);
        }
        if !rest.is_empty() {
            let element = Term::element("$value").at(at, &[]);
            let mut value = steps_into(element, rest, path.timed, at);
            if let Some(zero) = path.zero.term(profile) {
                value = call("coalesce", vec![value, zero]).at(at, &[]);
            }
            list = call("list_map", vec![list])
                .with("as", "$value")
                .with("do", value)
                .at(at, &[]);
        }
        let name = format!("$values.{}", written(&path.steps));
        self.zeros.push((name.clone(), empty_list()));
        self.set(0, &name, list);
        Some(name)
    }

    /// The column that has each value of several fields in a copy of the event
    /// of its own: `group(principal.ip, target.ip)`.
    pub(super) fn gathered(&mut self, profile: &Profile, of: &[Path], at: ByteSpan) -> String {
        let named = matches!(self.source, Source::Events);
        let lists = of
            .iter()
            .map(|path| {
                // The id and the time of an event have the source's own names.
                let own = Term::field("$time", None).at(at, &[]);
                let value = match written(&path.steps).as_str() {
                    "metadata.id" if named => Term::field("$id", None).at(at, &[]),
                    "metadata.event_timestamp" if named => own,
                    "metadata.event_timestamp.seconds" if named => epoch_seconds(own).at(at, &[]),
                    _ => of_event(path, at),
                };
                if path.repeats() {
                    return call("coalesce", vec![value, empty_list()]).at(at, &[]);
                }
                let value = match path.zero.term(profile) {
                    Some(zero) => call("coalesce", vec![value, zero]).at(at, &[]),
                    None => value,
                };
                call("list", vec![value]).at(at, &[])
            })
            .collect();
        let shown: Vec<String> = of.iter().map(|path| written(&path.steps)).collect();
        let shown = format!("group({})", shown.join(", "));
        let (list, element) = (format!("$list.{shown}"), format!("$element.{shown}"));
        let all = call("list_concat", lists).at(at, &[]);
        let once = call("list_distinct", vec![all.again()]).at(at, &[]);
        let all = Term::open(&profile.unknown("group_twice"), all, once).at(at, &[]);
        self.set(0, &list, all);
        self.unnest(0, &list, &element);
        let value = Term::field(&element, None).at(at, &[]);
        let zero = of.first().and_then(|path| path.zero.term(profile));
        if let Some(zero) = zero {
            self.zeros.push((element.clone(), zero.again()));
            self.set(1, &element, call("coalesce", vec![value, zero]).at(at, &[]));
        }
        element
    }

    /// The lists and the value that `any` or `all` of a path looks at, over
    /// the event's own lists.
    pub(super) fn quantified(
        &mut self,
        profile: &Profile,
        path: &Path,
        at: ByteSpan,
    ) -> Quantified {
        let mut parts: Vec<&[Step]> = Vec::new();
        let mut from = 0;
        for (i, step) in path.steps.iter().enumerate() {
            if let Step::Field { repeated: true, .. } = step {
                parts.push(path.steps.get(from..=i).unwrap_or_default());
                from = i + 1;
            }
        }
        let rest = path.steps.get(from..).unwrap_or_default();
        match parts.first() {
            Some(first) => self.ask_graph(first),
            None => {
                self.ask_graph(&path.steps);
                if path.timed {
                    self.ask_graph(path.steps.split_last().map_or(&[], |(_, time)| time));
                }
            }
        }
        let mut levels: Vec<(Term, String)> = Vec::new();
        for (n, part) in parts.iter().enumerate() {
            let list = if n == 0 {
                let shown = written(part);
                let value = call("coalesce", vec![value_of(None, part, at), empty_list()]);
                self.zeros.push((shown.clone(), empty_list()));
                self.set(0, &shown, value.at(at, &[]));
                Term::field(&shown, None)
            } else {
                let mut value = Term::element(&format!("$m{n}"));
                for step in *part {
                    value = step_into(value, step, at);
                }
                call("coalesce", vec![value, empty_list()])
            };
            levels.push((list.at(at, &[]), format!("$m{}", n + 1)));
        }
        let mut leaf = match levels.last() {
            Some((_, name)) => Term::element(name),
            None => Term::field(&written(&path.steps), None),
        }
        .at(at, &[]);
        leaf = steps_into(leaf, rest, path.timed, at);
        if let (false, Some(zero)) = (rest.is_empty(), path.zero.term(profile)) {
            leaf = call("coalesce", vec![leaf, zero]).at(at, &[]);
        }
        Quantified {
            levels,
            leaf,
            zero: path.zero.clone(),
        }
    }

    /// The source with its zero values and its unnesting, over `from`.
    ///
    /// An event with no element stays: the page's copies of an event include
    /// the one whose second `about` has no `ip`, with "" for it.
    #[verus_verify]
    #[verus_spec(r =>
        ensures
            self.unnests_nothing() ==> sets_over(r.formal(), from.formal(), self.depths@[0].0@),
    )]
    pub(super) fn plan(&self, from: Plan, at: ByteSpan) -> Plan {
        let mut plan = from;
        let mut depth = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                depth <= self.depths@.len(),
                self.unnests_nothing() && depth == 0 ==> plan.formal() == from.formal(),
                self.unnests_nothing() && depth > 0 ==> sets_over(plan.formal(), from.formal(), self.depths@[0].0@),
            decreases self.depths@.len() - depth,
        ))]
        while depth < self.depths.len() {
            let (set, lists) = &self.depths[depth];
            if !set.is_empty() {
                plan = plan.map(copied(set)).at(at, &[]);
            }
            let mut i = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    i <= lists@.len(),
                    lists@ == self.depths@[depth as int].1@,
                    depth < self.depths@.len(),
                    self.unnests_nothing() ==> sets_over(plan.formal(), from.formal(), self.depths@[0].0@),
                decreases lists@.len() - i,
            ))]
            while i < lists.len() {
                let (list, element) = &lists[i];
                plan = plan
                    .expand(
                        vec![(list.clone(), element.clone())],
                        DropKeep::Keep,
                        DropKeep::Keep,
                        Maps::One,
                    )
                    .at(at, &[]);
                i += 1;
            }
            depth += 1;
        }
        plan
    }

    /// The columns this input made, which a join has to carry.
    pub(super) fn columns(&self) -> Vec<String> {
        let mut out = Vec::new();
        let mut seen = BTreeSet::new();
        for (set, _) in &self.depths {
            for (name, _) in set {
                if seen.insert(name) {
                    out.push(name.clone());
                }
            }
        }
        out
    }

    /// Whether any repeated field is unnested, so that one event may give
    /// several rows.
    pub(super) fn unnests(&self) -> bool {
        self.depths.iter().any(|(_, lists)| !lists.is_empty())
    }
}

#[cfg(test)]
mod tests {
    use opentide_core::ByteSpan;

    use super::{Input, Raw, Root, Source, walk};
    use crate::yaral::profile;

    /// What `Input::read` makes of a path of the event's fields, read whole.
    fn read_whole(names: &[&str]) -> (Input, String) {
        let raw: Vec<Raw> = names.iter().map(|n| Raw::Name((*n).to_owned())).collect();
        let path = walk(Root::Event, &raw);
        let at = ByteSpan::new(0, 0);
        let mut input = Input::new("e", Source::Events, at);
        let name = input.read(profile().unwrap(), &path, true, at);
        (input, name)
    }

    /// Read whole, a repeated field with a field behind it is still unnested, as
    /// it is where it is read as one of its elements: only the last field of a
    /// path is kept as the list it is. (`about` is repeated, `hostname` is not.)
    #[test]
    fn a_repeated_field_behind_which_a_path_goes_on_is_unnested_when_read_whole() {
        let (input, name) = read_whole(&["about", "hostname"]);
        assert!(input.unnests());
        assert_eq!(name, "about.hostname");
        assert_eq!(input.depths.len(), 2);
        assert_eq!(input.depths[0].1.len(), 1);
        assert_eq!(input.depths[0].1[0].0, "about");
    }

    /// The last repeated field is the list read whole: it is not unnested, and
    /// the one above it is. (`intermediary` and its `ip` are both repeated.)
    #[test]
    fn the_last_field_of_a_path_that_is_repeated_is_kept_as_a_list() {
        let (input, name) = read_whole(&["principal", "ip"]);
        assert!(!input.unnests());
        assert_eq!(name, "principal.ip");
        let (input, name) = read_whole(&["intermediary", "ip"]);
        let unnested: Vec<&str> = input
            .depths
            .iter()
            .flat_map(|(_, lists)| lists.iter().map(|(list, _)| list.as_str()))
            .collect();
        assert_eq!(unnested, ["intermediary"]);
        assert_eq!(name, "intermediary.ip");
    }
}
