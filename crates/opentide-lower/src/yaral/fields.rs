//! What a field path reads: its type in the UDM catalogue, so that an absent
//! field has the zero value of that type, and each event variable's input,
//! the source with those values and its repeated fields unnested.
//!
//! Verus: proved in #5246
//!
//! Of a place and a key of a path it is proved that they pick some value, not which (`picks`).
use opentide_core::ByteSpan;
use opentide_mir::spelled::characters;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::number;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value, listed};
use vstd::prelude::*;
use vstd::slice::slice_subrange;

#[cfg(verus_keep_ghost)]
use super::beside::{answers, beside, gives_some, lemma_written_beside};
#[cfg(verus_keep_ghost)]
use super::captures::lemma_nothing;
#[cfg(verus_keep_ghost)]
use super::catalogue::{
    enum_at, is_plain, meant, message_of, plain_at, typing_of, zero_is_plain, zero_of_enum,
};
use super::catalogue::{field_of, has_field, is_time, nowhere, start_at, zero_at};
use super::coded::or_else;
#[cfg(verus_keep_ghost)]
use super::each::lists_in;
#[cfg(verus_keep_ghost)]
use super::event_rows::whole_of;
#[cfg(verus_keep_ghost)]
use super::expr::lemma_placed_worth;
#[cfg(verus_keep_ghost)]
use super::fits::{has, input_grows, own_root, source_root};
use super::gathering::{all_once, list_of};
#[cfg(verus_keep_ghost)]
use super::gathering::{
    between, gathered_items, gathered_right, given_by, group_text_of, lists_all, names_of,
    one_or_zero, reads_fields, repeats_in,
};
#[cfg(verus_keep_ghost)]
use super::laid::{
    goes_through, has_set, has_unnested, laid_out, lemma_deeper, lemma_deeper_same,
    lemma_list_on_way, lemma_nothing_laid, lemma_one_path, lemma_open_more, lemma_open_there,
    lemma_set_beside, lemma_set_more, lemma_set_one, lemma_source_read, lemma_unnest_one,
    message_at, open_ready, opens_at, opens_for, opens_more, opens_more_none, opens_those,
    plain_raw, set_ready, sets_at, sets_same, sets_term, under_of, unnests_as, whole_at_top,
};
#[cfg(verus_keep_ghost)]
use super::meaning::asked::{Step as Meant, Typing};
#[cfg(verus_keep_ghost)]
use super::meaning::fields::{open_zero, start, step_of, stepped, typed_after};
use super::named::Names;
#[cfg(verus_keep_ghost)]
use super::node_rows::{
    chained, last_of, lemma_chain_set, lemma_chain_spread, reading_right, spreads,
};
#[cfg(verus_keep_ghost)]
use super::numbers::lemma_open_worth;
#[cfg(verus_keep_ghost)]
use super::opened::{is_list, last_open, lemma_last_open};
#[cfg(verus_keep_ghost)]
use super::own::{
    all_fields, cell_of, column_read, filled, is_message, lemma_fields_are, lemma_first_steps,
    lemma_list_set, lemma_member, lemma_value_set, lemma_walked_repeats, lemma_zero_is, names_only,
    of_a_time, or_none, repeated_at, set_right, stand_in, typed_as, zero_value,
};
#[cfg(verus_keep_ghost)]
use super::own_rows::sets_over;
use super::picks;
#[cfg(verus_keep_ghost)]
use super::spelled::unique::reader_steps;
#[cfg(verus_keep_ghost)]
use super::spelled::{
    Said, all_said, below_root, consumed, ends_repeated, escaped, message_in, named_root,
    not_unnested, read_name, said, walked, with_step, written_as,
};
#[cfg(verus_keep_ghost)]
use super::unnested::{
    Reading, column_of, depth_of, element_of, filling, lemma_element_unique, lemma_first, source_of,
};
use crate::eql::value::{decimal, written as number};
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::decimal as decimal_text;
/// A step as the query writes it: `.name`, `["k"]` or `[0]`.
pub(super) use opentide_yaral::reading::Step as Raw;

use super::columns::epoch_seconds;
#[cfg(verus_keep_ghost)]
use super::nested::names_typed;
use crate::called::mapped;
use crate::called::plain_call;
#[cfg(verus_keep_ghost)]
use crate::called::{all_worth, lemma_call_worth, made_call};
#[cfg(verus_keep_ghost)]
use crate::called::{lemma_mapped_worth, over_each};
#[cfg(verus_keep_ghost)]
use crate::cast::as_kind;
use crate::cast::{as_a, count};
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Constant, Duration, Plan, Term};
#[cfg(verus_keep_ghost)]
use crate::kuery::meaning::under_keys;
#[cfg(verus_keep_ghost)]
use crate::made::nodes::each_two;
#[cfg(verus_keep_ghost)]
use crate::made::{dressed, each, each_pair, pair, plainly, says_term};
use crate::profile::Profile;
use crate::texts::number::double;
#[cfg(verus_keep_ghost)]
use crate::told::{
    child, gives, lemma_constant_worth, lemma_get_gives, lemma_get_named, lemma_plain_gives,
    lemma_text_worth, worth,
};
use crate::words::{DropKeep, Fraction, Kind, Maps};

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
    /// The catalogue does not have the field: the message and the names that lead to it.
    Open(String),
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
            Self::Open(name) => {
                let mut why = profile.unknown("uncatalogued_type");
                let mut id = why.id.clone();
                id.push(':');
                id.push_str(name.as_str());
                why.id = id;
                let made = Term::any(&why);
                proof! {
                    letters!["yaral" "uncatalogued_type" "yaral:uncatalogued_type:"];
                    if profile.says().language == "yaral"@ {
                        assert(why.name() =~= open_zero(name@));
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

#[verus_verify]
impl Path {
    /// Whether a field of it is a repeated one, of which no element is picked.
    #[verus_spec(r =>
        ensures
            r == repeats_in(self.steps@),
    )]
    pub(super) fn repeats(&self) -> bool {
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= self.steps@.len(),
                forall|k: int| 0 <= k < i ==> !((#[trigger] self.steps@[k]) matches Step::Field { repeated, .. } && repeated),
            decreases self.steps@.len() - i,
        ))]
        while i < self.steps.len() {
            if matches!(self.steps[i], Step::Field { repeated: true, .. }) {
                return true;
            }
            i += 1;
        }
        false
    }
}

verus! {

/// A value, or where it is missing the whole seconds of a time, the fraction cut downward. A
/// number is counted as seconds.
pub(super) open spec fn or_floored(value: Value, time: Value) -> Value {
    if value is Missing {
        number::cast(
            as_kind(time, Kind::Time, Some(1_000_000_000int)),
            Kind::Int,
            Some(1_000_000_000int),
            Fraction::Floor,
        )
    } else {
        value
    }
}

/// What the names have under a value, the last of them being the `seconds` of a time: where
/// there is none of that name, the seconds of the time itself.
pub(super) open spec fn seconds_under(v: Value, names: Seq<Text>) -> Value {
    if names.len() == 0 {
        v
    } else {
        or_floored(under_keys(v, names), under_keys(v, names.drop_last()))
    }
}

/// The same of the columns of the row.
pub(super) open spec fn seconds_read(s: Scope, element: Option<Text>, steps: Seq<Step>) -> Value {
    or_floored(
        cell_of(s, column_read(element, all_said(steps))),
        cell_of(s, column_read(element, all_said(steps.take(steps.len() - 1)))),
    )
}

/// Where the last repeated field of which no element is picked is: -1 where there is none.
pub(super) open spec fn last_list(steps: Seq<Step>) -> int
    decreases steps.len(),
{
    if steps.len() == 0 {
        -1
    } else if is_a_list(steps.last()) {
        steps.len() - 1
    } else {
        last_list(steps.drop_last())
    }
}

/// What the event has of the seconds of a time.
pub(super) open spec fn seconds_listed(s: Scope, steps: Seq<Step>) -> Value {
    let last = last_list(steps);
    if last < 0 {
        if steps.len() == 0 {
            cell_of(s, column_read(None, all_said(steps)))
        } else {
            seconds_read(s, None, steps)
        }
    } else {
        over_each(
            or_none(cell_of(s, written_as(all_said(steps.take(last + 1))))),
            |x: Value| seconds_under(x, names_typed(steps.skip(last + 1))),
        )
    }
}

/// Whether `k` is the last step that is a repeated field of which no element is picked.
pub(super) open spec fn is_last_open(open: Seq<bool>, k: int) -> bool {
    &&& 0 <= k < open.len()
    &&& open[k]
    &&& forall|j: int| k < j < open.len() ==> !#[trigger] open[j]
}

/// Whether a function of arrays gets a column for a path: the steps reach to the last repeated
/// field, and from behind the first one up to it each is a field.
pub(super) open spec fn has_values(steps: Seq<Step>, open: Seq<bool>, first: int) -> bool {
    exists|k: int| #[trigger]
        is_last_open(open, k) && first + 1 <= steps.len() && k < steps.len() && forall|j: int|
            first < j <= k ==> (#[trigger] steps[j]) is Field
}

/// The list that such a column holds, `first` and `last` being the first and last repeated
/// fields: the column of the first, empty where it is missing; under it the names of the fields
/// down to the last, which `get` reads of every element at once; and of each element of that,
/// what the fields behind the last have, or the zero value.
pub(super) open spec fn values_of(
    w: World,
    s: Scope,
    steps: Seq<Step>,
    zero: Zero,
    first: int,
    last: int,
) -> Value {
    let down = under_keys(
        or_none(cell_of(s, written_as(all_said(steps.take(first + 1))))),
        names_typed(steps.subrange(first + 1, last + 1)),
    );
    let list = if last == first {
        down
    } else {
        or_none(down)
    };
    if last + 1 == steps.len() {
        list
    } else {
        over_each(
            list,
            |x: Value| filled(w, false, zero, under_keys(x, names_typed(steps.skip(last + 1)))),
        )
    }
}

/// Whether a term is worth what the names have under the column, the column being empty where
/// it is missing.
spec fn gives_below(w: World, s: Scope, term: Term, column: Text, names: Seq<Text>) -> bool {
    worth(w, term, s, under_keys(or_none(cell_of(s, column)), names))
}

proof fn lemma_one_last(open: Seq<bool>, a: int, b: int)
    requires
        is_last_open(open, a),
        is_last_open(open, b),
    ensures
        a == b,
{
}

/// The element that a list function looks at, as a term reads it.
proof fn lemma_element_read(w: World, s: Scope, bare: Term, placed: Term, x: Value)
    requires
        plainly(bare.formal()),
        dressed(placed.formal(), bare.formal()),
        forall|t: means::Term| #[trigger]
            says_term(bare.formal(), t) ==> t == means::Term::Element("$value"@),
    ensures
        worth(w, placed, s.element(0, "$value"@, x), x),
{
    let here = s.element(0, "$value"@, x);
    assert(worth(w, bare, here, x)) by {
        assert forall|t: means::Term| #[trigger] says_term(bare.formal(), t) implies gives(
            w,
            t,
            here,
            x,
        ) by {
            lemma_plain_gives(w, t, here, x);
        }
    }
    lemma_placed_worth(w, placed, bare, here, x);
}

} // verus!
#[verus_verify]
impl Path {
    /// The list of [`Input::values_below`] and its column's name: `first` is the first
    /// repeated field, which is not the last step.
    #[verus_spec(r =>
        requires
            first < self.open@.len(),
            self.open@[first as int],
        ensures
            r is Some <==> has_values(self.steps@, self.open@, first as int),
            r matches Some(made) ==> made.0@ == "$values."@ + written_as(all_said(self.steps@))
                && plainly(made.1.formal())
                && forall|k: int| #[trigger] is_last_open(self.open@, k) && profile.says().language == "yaral"@
                    && all_fields(self.steps@) && !self.timed ==> forall|w: World, s: Scope|
                    #![trigger worth(w, made.1, s, values_of(w, s, self.steps@, self.zero, first as int, k))]
                    worth(w, made.1, s, values_of(w, s, self.steps@, self.zero, first as int, k)),
    )]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(clippy::too_many_lines, reason = "one walk, with its proof")
    )]
    fn values(&self, profile: &Profile, first: usize, at: ByteSpan) -> Option<(String, Term)> {
        let mut n = self.open.len();
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                n <= self.open@.len(),
                first < n,
                self.open@[first as int],
                forall|j: int| n <= j < self.open@.len() ==> !#[trigger] self.open@[j],
            decreases n,
        ))]
        while !self.open[n - 1] {
            n -= 1;
        }
        let innermost = n - 1;
        proof! {
            assert(is_last_open(self.open@, innermost as int));
            assert forall|k: int| #[trigger] is_last_open(self.open@, k) implies k == innermost by {
                lemma_one_last(self.open@, k, innermost as int);
            }
        }
        if first + 1 > self.steps.len() || innermost - first > self.steps.len() - (first + 1) {
            return None;
        }
        let above = slice_subrange(self.steps.as_slice(), 0, first + 1);
        let levels = slice_subrange(self.steps.as_slice(), first + 1, innermost + 1);
        let rest = slice_subrange(self.steps.as_slice(), innermost + 1, self.steps.len());
        let mut k = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                k <= levels@.len(),
                levels@ == self.steps@.subrange(first + 1, innermost + 1),
                first <= innermost < self.steps@.len(),
                forall|j: int| 0 <= j < k ==> (#[trigger] levels@[j]) is Field,
                is_last_open(self.open@, innermost as int),
            decreases levels@.len() - k,
        ))]
        while k < levels.len() {
            if !matches!(levels[k], Step::Field { .. }) {
                proof! {
                    assert(self.steps@[first + 1 + k] == levels@[k as int]);
                    assert forall|j: int| #[trigger] is_last_open(self.open@, j) implies j == innermost by {
                        lemma_one_last(self.open@, j, innermost as int);
                    }
                }
                return None;
            }
            k += 1;
        }
        proof! {
            assert forall|j: int| first < j <= innermost implies (#[trigger] self.steps@[j]) is Field by {
                assert(levels@[j - first - 1] == self.steps@[j]);
            }
        }
        proof_decl! {
            let ghost proved = profile.says().language == "yaral"@ && all_fields(self.steps@) && !self.timed;
            let ghost names = names_typed(levels@);
            let ghost column = written_as(all_said(self.steps@.take(first + 1)));
        }
        let head = value_of(None, above, at);
        proof_decl! { let ghost head_read = head; }
        let mut list = or_empty(head, at);
        proof! {
            assert(above@ =~= self.steps@.take(first + 1));
            assert(names.take(0) =~= Seq::<Seq<char>>::empty());
            if proved {
                assert(all_fields(above@));
                assert forall|w: World, s: Scope| #[trigger]
                    gives_below(w, s, list, column, names.take(0)) by {
                    assert(column_read(text_there(None), all_said(above@)) == column);
                    assert(worth(w, head_read, s, cell_of(s, column)));
                }
            }
        }
        // `get` of a list reads each element, and gives one list.
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= levels@.len(),
                forall|j: int| 0 <= j < levels@.len() ==> (#[trigger] levels@[j]) is Field,
                names == names_typed(levels@),
                plainly(list.formal()),
                proved ==> forall|w: World, s: Scope| #[trigger]
                    gives_below(w, s, list, column, names.take(i as int)),
            decreases levels@.len() - i,
        ))]
        while i < levels.len() {
            proof_decl! { let ghost before = list; }
            list = step_into(list, &levels[i], at);
            proof! {
                assert(levels@[i as int] is Field);
                assert(names.take(i + 1).drop_last() =~= names.take(i as int));
                assert(names.take(i + 1).last() == names[i as int]);
                if proved {
                    assert forall|w: World, s: Scope| #[trigger]
                        gives_below(w, s, list, column, names.take(i + 1)) by {
                        assert(gives_below(w, s, before, column, names.take(i as int)));
                    }
                }
            }
            i += 1;
        }
        proof! { assert(names.take(levels@.len() as int) =~= names); }
        proof! {
            if levels@.len() == 0 {
                assert(names =~= Seq::<Seq<char>>::empty());
                if proved {
                    assert forall|w: World, s: Scope| #[trigger] worth(w, list, s, under_keys(or_none(cell_of(s, column)), names)) by {
                        assert(gives_below(w, s, list, column, names));
                    }
                }
            }
        }
        if !levels.is_empty() {
            proof_decl! { let ghost before = list; }
            list = or_empty(list, at);
            proof! {
                if proved {
                    assert forall|w: World, s: Scope| #[trigger] worth(w, list, s, or_none(under_keys(or_none(cell_of(s, column)), names))) by {
                        assert(gives_below(w, s, before, column, names));
                    }
                }
            }
        }
        proof! {
            if rest@.len() == 0 {
                if proved {
                    assert forall|w: World, s: Scope| #[trigger] worth(w, list, s, values_of(w, s, self.steps@, self.zero, first as int, innermost as int)) by {
                        let above_v = or_none(cell_of(s, column));
                        assert(levels@.len() == innermost - first);
                        assert(innermost + 1 == self.steps@.len());
                    }
                }
            }
        }
        if !rest.is_empty() {
            proof_decl! {
                let ghost whole = list;
                let ghost behind = names_typed(rest@);
                let ghost zero = self.zero;
            }
            let element = Term::element("$value");
            proof_decl! { let ghost bare = element; }
            let element = element.at(at, &[]);
            proof_decl! { let ghost placed = element; }
            let mut value = steps_into(element, rest, self.timed, at);
            proof_decl! { let ghost read = value; }
            if let Some(zero) = self.zero.term(profile) {
                proof_decl! { let ghost none = zero; }
                let made = or_else(value, zero);
                proof_decl! { let ghost unplaced = made; }
                value = made.at(at, &[]);
                proof! {
                    assert forall|w: World, s: Scope, v: Value| #[trigger] worth(w, unplaced, s, v) implies worth(w, value, s, v) by {
                        lemma_placed_worth(w, value, unplaced, s, v);
                    }
                    if proved {
                        assert(all_fields(rest@));
                        assert forall|w: World, s: Scope, x: Value| #[trigger] worth(w, value, s.element(0, "$value"@, x), filled(w, false, self.zero, under_keys(x, behind))) by {
                            let here = s.element(0, "$value"@, x);
                            lemma_element_read(w, s, bare, placed, x);
                            assert(worth(w, read, here, under_keys(x, behind)));
                            assert(worth(w, none, here, zero_value(w, self.zero)));
                            assert(worth(w, unplaced, here, filled(w, false, self.zero, under_keys(x, behind))));
                        }
                    }
                }
            } else {
                proof! {
                    if proved {
                        assert(all_fields(rest@));
                        assert forall|w: World, s: Scope, x: Value| #[trigger] worth(w, value, s.element(0, "$value"@, x), filled(w, false, self.zero, under_keys(x, behind))) by {
                            lemma_element_read(w, s, bare, placed, x);
                            assert(worth(w, read, s.element(0, "$value"@, x), under_keys(x, behind)));
                        }
                    }
                }
            }
            let made = mapped(list, "$value", value);
            proof_decl! { let ghost bare_list = made; }
            list = made.at(at, &[]);
            proof! {
                if proved {
                    assert forall|w: World, s: Scope| #[trigger] worth(w, list, s, values_of(w, s, self.steps@, self.zero, first as int, innermost as int)) by {
                        let above_v = or_none(cell_of(s, column));
                        let down = under_keys(above_v, names);
                        let v = if innermost == first { down } else { or_none(down) };
                        assert(levels@.len() == innermost - first);
                        assert(worth(w, whole, s, v));
                        let f = |x: Value| filled(w, false, self.zero, under_keys(x, behind));
                        assert(behind =~= names_typed(self.steps@.skip(innermost + 1))) by {
                            assert(rest@ =~= self.steps@.skip(innermost + 1));
                        }
                        assert forall|i: int| !(v is Missing) && 0 <= i < listed(v).len() implies worth(
                            w,
                            value,
                            s.element(0, "$value"@, #[trigger] listed(v)[i]),
                            f(listed(v)[i]),
                        ) by {}
                        lemma_mapped_worth(w, bare_list, whole, "$value"@, value, s, v, f);
                        lemma_placed_worth(w, list, bare_list, s, over_each(v, f));
                        assert(over_each(v, f) == values_of(w, s, self.steps@, self.zero, first as int, innermost as int));
                    }
                }
            }
        }
        let column_name = written(self.steps.as_slice());
        proof! {
            reveal_strlit("");
            assert("$values."@ + column_name@ + ""@ =~= "$values."@ + column_name@);
        }
        Some((glued("$values.", column_name.as_str(), ""), list))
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

/// The list that one field of a `group` gives.
#[verus_spec(r =>
    ensures
        reads_fields(*path, named) && profile.says().language == "yaral"@ ==> forall|w: World, s: Scope|
            #![trigger worth(w, r, s, given_by(w, s, *path))]
            worth(w, r, s, given_by(w, s, *path)),
)]
fn gathered_of(profile: &Profile, path: &Path, named: bool, at: ByteSpan) -> Term {
    let shown = written(path.steps.as_slice());
    // The id and the time of an event have the source's own names.
    let value = if named && shown.as_str() == "metadata.id" {
        Term::field("$id", None).at(at, &[])
    } else if named && shown.as_str() == "metadata.event_timestamp" {
        Term::field("$time", None).at(at, &[])
    } else if named && shown.as_str() == "metadata.event_timestamp.seconds" {
        epoch_seconds(Term::field("$time", None).at(at, &[])).at(at, &[])
    } else {
        of_event(path, at)
    };
    proof_decl! {
        let ghost read = value;
        let ghost told = reads_fields(*path, named) && profile.says().language == "yaral"@;
        let ghost name = written_as(all_said(path.steps@));
    }
    proof! {
        assert(told ==> forall|w: World, s: Scope| #[trigger] worth(w, read, s, cell_of(s, name)));
    }
    if path.repeats() {
        let r = or_empty(value, at);
        proof! {
            if told {
                assert forall|w: World, s: Scope| #[trigger] worth(w, r, s, given_by(w, s, *path)) by {
                    assert(worth(w, read, s, cell_of(s, name)));
                }
            }
        }
        return r;
    }
    let value = match path.zero.term(profile) {
        Some(zero) => {
            proof_decl! { let ghost none = zero; }
            let made = or_else(value, zero);
            proof_decl! { let ghost bare = made; }
            let value = made.at(at, &[]);
            proof! {
                if told {
                    assert forall|w: World, s: Scope| #[trigger] worth(w, value, s, filled(w, false, path.zero, cell_of(s, name))) by {
                        let cell = cell_of(s, name);
                        let v = if cell is Missing { zero_value(w, path.zero) } else { cell };
                        assert(worth(w, read, s, cell));
                        assert(worth(w, none, s, zero_value(w, path.zero)));
                        assert(worth(w, bare, s, v));
                        lemma_placed_worth(w, value, bare, s, v);
                    }
                }
            }
            value
        }
        None => value,
    };
    proof_decl! { let ghost filled = value; }
    let r = list_of(value, at);
    proof! {
        if told {
            assert forall|w: World, s: Scope| #[trigger] worth(w, r, s, given_by(w, s, *path)) by {
                let cell = cell_of(s, name);
                let v = if cell is Missing { zero_value(w, path.zero) } else { cell };
                assert(worth(w, read, s, cell));
                assert(worth(w, filled, s, v));
            }
        }
    }
    r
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

/// The text of one that is there.
spec fn as_said(of: Option<String>) -> Option<Text> {
    match of {
        Some(text) => Some(text@),
        None => None,
    }
}

/// How many of the first `i` steps are looked at for what is unnested: not the last
/// one of a path that is read whole.
pub(super) open spec fn read_so_far(of: Typing, under: Seq<Meant>, i: int, whole: bool) -> int {
    if whole && i == under.len() && i > 0 && repeated_at(of, under, i - 1) {
        i - 1
    } else {
        i
    }
}

/// The column of a list that is unnested at a depth.
proof fn lemma_list_column(of: Typing, list: Seq<Meant>, depth: nat, shown: Text, column: Text)
    requires
        depth == super::unnested::level_of(of, whole_of(list)),
        shown == super::spelled::unique::spelled(list),
        column == if depth == 0 {
            shown
        } else {
            "$list."@ + shown + ""@
        },
    ensures
        column == column_of(of, whole_of(list)),
{
    reveal_strlit("");
    assert("$list."@ + shown + ""@ =~= "$list."@ + shown);
}

/// Whether a path has a place or a key, and nothing is unnested for it: no field of it is
/// repeated but one whose element a place or a key picks, or the last where its list is read
/// whole.
pub(super) open spec fn picks_beside(steps: Seq<Step>, whole: bool) -> bool {
    &&& exists|k: int| 0 <= k < steps.len() && !((#[trigger] steps[k]) is Field)
    &&& forall|k: int|
        0 <= k < steps.len() && ((#[trigger] steps[k]) matches Step::Field { repeated, .. }
            && repeated) ==> whole && k == steps.len() - 1
}

/// Whether some step is a key.
pub(super) open spec fn keyed(raw: Seq<Raw>) -> bool {
    exists|k: int| 0 <= k < raw.len() && (#[trigger] raw[k]) is Key
}

/// Whether each step that is told as one that reads a whole list is a repeated field, of
/// which no element is picked. A key tells the steps before it otherwise.
pub(super) open spec fn open_repeats(open: Seq<bool>, steps: Seq<Said>) -> bool {
    forall|k: int|
        0 <= k < open.len() && #[trigger] open[k] ==> (steps[k] matches Said::Field(_, true))
}

/// Whether no step before the last is a repeated field.
pub(super) open spec fn lists_last(steps: Seq<Said>) -> bool {
    forall|i: int| 0 <= i < steps.len() - 1 ==> !(#[trigger] steps[i] matches Said::Field(_, true))
}

/// Whether a path is an enum to the lowering where the schema says so. What a
/// key gives is text to the lowering, whatever the schema says of the value.
pub(super) open spec fn enum_as(found: bool, typing: Typing, keyed: bool) -> bool {
    &&& found ==> typing is Enum
    &&& !keyed && typing is Enum ==> found
}

/// The type behind the steps and one more.
pub(super) proof fn lemma_typed_push(of: Typing, steps: Seq<Meant>, step: Meant)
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
        !keyed(raw@) ==> open_repeats(r.open@, all_said(r.steps@)),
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
            !keyed(raw@.take(i as int)) ==> open_repeats(open@, all_said(steps@)),
            timed && !keyed(raw@.take(i as int)) ==> of_a_time(
                meant(root),
                raw@.take(i as int).map_values(|step: Raw| step_of(step)),
            ),
        decreases raw@.len() - i,
    ))]
    while i < raw.len() {
        proof_decl! { let ghost (before, opened) = (all_said(steps@), open@); }
        proof! { lemma_one_more_step(meant(root), raw@, i as int); }
        proof! {
            assert(raw@.take(i + 1).drop_last() =~= raw@.take(i as int));
            assert(all_said(steps@).len() == steps@.len());
        }
        match &raw[i] {
            Raw::Name(name) => {
                mapped = false;
                timed = i > 0 && is_time(&current) && name.as_str() == "seconds";
                let (repeated, next) = field_of(&current, name.as_str());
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
                let label = has_field(&current, "key")
                    && repeats_last(steps.as_slice())
                    && has_field(&current, "value");
                if label {
                    let (_, value) = field_of(&current, "value");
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
        proof! {
            if !keyed(raw@.take(i + 1)) {
                let said = all_said(steps@);
                assert forall|k: int| 0 <= k < open@.len() && #[trigger] open@[k] implies (said[k] matches Said::Field(_, true)) by {
                    if k < before.len() {
                        assert(opened[k]);
                        assert(before[k] matches Said::Field(_, true));
                    }
                }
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
    let zero = zero_at(&current, mapped);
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
    let all = characters(key);
    let n = all.len();
    let mut i = 0;
    proof! { assert(out@ =~= old(out)@ + escaped(key@.take(0))); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            all@ == key@,
            n == key@.len(),
            i <= n,
            out@ == old(out)@ + escaped(key@.take(i as int)),
        decreases n - i,
    ))]
    while i < n {
        let c = all[i];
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
#[verus_verify]
#[verus_spec(r =>
    ensures
        r@ == placeless(name@, false),
)]
pub(super) fn without_places(name: &str) -> String {
    let all = characters(name);
    let n = all.len();
    let mut out = String::from_str("");
    let mut skipping = false;
    let mut i = 0;
    proof! {
        reveal_strlit("");
        assert(name@.subrange(0, n as int) =~= name@);
        assert(out@ + placeless(name@, false) =~= placeless(name@, false));
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= n,
            all@ == name@,
            n == name@.len(),
            placeless(name@, false) == out@ + placeless(name@.subrange(i as int, n as int), skipping),
        invariant_except_break
            true,
        ensures
            placeless(name@, false) == out@,
        decreases n - i,
    ))]
    while i < n {
        let c = all[i];
        proof_decl! { let ghost rest = name@.subrange(i as int, n as int); }
        proof! {
            assert(rest.subrange(1, rest.len() as int) =~= name@.subrange(i + 1, n as int));
            assert(rest[0] == c);
        }
        if c == '[' {
            if i + 1 < n && all[i + 1] == '"' {
                proof! {
                    assert(rest[1] == '"');
                    assert(out@ + Seq::<char>::empty() =~= out@);
                }
                break;
            }
            skipping = true;
        } else if skipping {
            skipping = c != ']';
        } else {
            proof_decl! { let ghost before = out@; }
            out.push(c);
            proof! {
                assert(before + (seq![c] + placeless(name@.subrange(i + 1, n as int), false))
                    =~= out@ + placeless(name@.subrange(i + 1, n as int), false));
            }
        }
        i += 1;
        proof! {
            if i == n {
                assert(name@.subrange(i as int, n as int) =~= Seq::<char>::empty());
                assert(out@ + Seq::<char>::empty() =~= out@);
            }
        }
    }
    proof! {
        if n == 0 {
            assert(out@ =~= placeless(name@, false));
        }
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
pub(super) fn glued(a: &str, b: &str, c: &str) -> String {
    let mut out = a.to_owned();
    out.push_str(b);
    out.push_str(c);
    out
}

verus! {

/// A column's name up to its first `["`, where each `[` and what follows it up to its `]`
/// are left out, or all that follows it where no `]` does. `skipping` says that a `[` is open.
pub(super) open spec fn placeless(name: Seq<char>, skipping: bool) -> Seq<char>
    decreases name.len(),
{
    if name.len() == 0 || (name[0] == '[' && name.len() > 1 && name[1] == '"') {
        Seq::empty()
    } else {
        let rest = name.subrange(1, name.len() as int);
        if name[0] == '[' {
            placeless(rest, true)
        } else if skipping {
            placeless(rest, name[0] != ']')
        } else {
            seq![name[0]] + placeless(rest, false)
        }
    }
}

/// Whether some texts have one.
pub(super) open spec fn has_text(all: Seq<String>, text: Seq<char>) -> bool {
    exists|k: int| 0 <= k < all.len() && (#[trigger] all[k])@ == text
}

/// Whether a step is a repeated field of which no element is picked.
pub(super) open spec fn is_a_list(step: Step) -> bool {
    step matches Step::Field { repeated, .. } && repeated
}

/// Whether a place has the first repeated field of some steps, or is behind them all.
pub(super) open spec fn is_first_list(steps: Seq<Step>, k: int) -> bool {
    &&& 0 <= k <= steps.len()
    &&& forall|j: int| 0 <= j < k ==> !is_a_list(#[trigger] steps[j])
    &&& k < steps.len() ==> is_a_list(steps[k])
}

} // verus!
/// Where the first repeated field is, or how many steps there are.
#[verus_spec(r =>
    ensures
        r <= steps@.len(),
        is_first_list(steps@, r as int),
)]
pub(super) fn first_list(steps: &[Step]) -> usize {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= steps@.len(),
            forall|j: int| 0 <= j < i ==> !is_a_list(#[trigger] steps@[j]),
        ensures
            i <= steps@.len(),
            is_first_list(steps@, i as int),
        decreases steps@.len() - i,
    ))]
    while i < steps.len() && !matches!(steps[i], Step::Field { repeated: true, .. }) {
        i += 1;
    }
    i
}

/// `get`, one step at a time.
///
/// Of a field it is proved what it has. Of a place and a key, that they have some value where
/// what they pick of has one (`super::picks`): which, is pending (#5246).
#[verus_spec(r =>
    ensures
        answers(base) ==> answers(r),
        step matches Step::Field { name, .. } ==> plainly(r.formal()) && forall|w: World, s: Scope, v: Value|
            #[trigger] worth(w, base, s, v) ==> worth(w, r, s, child(v, name@)),
)]
pub(super) fn step_into(base: Term, step: &Step, at: ByteSpan) -> Term {
    match step {
        Step::Field { name, .. } => {
            let key = Term::text(name);
            proof_decl! { let ghost (of, word) = (base, key); }
            let r = got(base, key, at);
            proof! {
                assert forall|w: World, s: Scope| #[trigger] gives_some(w, word, s) by {
                    lemma_text_worth(w, word, s, name@);
                }
                assert forall|w: World, s: Scope, v: Value| #[trigger] worth(w, of, s, v)
                    implies worth(w, r, s, child(v, name@)) by {
                    lemma_text_worth(w, word, s, name@);
                }
            }
            r
        }
        Step::Index(n) => picks::place(base, *n, at),
        Step::Key(key) => picks::key(base, key, at),
        Step::Label(key) => picks::label(base, key, at),
    }
}

/// What a key of a value has.
#[verus_spec(r =>
    ensures
        plainly(r.formal()),
        forall|w: World, s: Scope, v: Value, name: Seq<char>|
            #![trigger worth(w, base, s, v), worth(w, key, s, Value::Str(name))]
            worth(w, base, s, v) && worth(w, key, s, Value::Str(name)) ==> worth(w, r, s, child(v, name)),
        forall|w: World, s: Scope| gives_some(w, base, s) && gives_some(w, key, s) ==> #[trigger] gives_some(w, r, s),
)]
pub(super) fn got(base: Term, key: Term, at: ByteSpan) -> Term {
    proof_decl! { let ghost (a, b) = (base, key); }
    let args = vec![base, key];
    proof! { assert(args@ =~= seq![a, b]); }
    let made = Term::call("get", args);
    proof_decl! { let ghost bare = made; }
    let r = made.at(at, &[]);
    proof! {
        assert forall|w: World, s: Scope, v: Value, name: Seq<char>|
            #![trigger worth(w, a, s, v), worth(w, b, s, Value::Str(name))]
            worth(w, a, s, v) && worth(w, b, s, Value::Str(name)) implies worth(w, r, s, child(v, name)) by {
            assert forall|x: means::Term| #[trigger] says_term(bare.formal(), x) implies gives(w, x, s, child(v, name)) by {
                let (f, xs) = (x->Call_0, x->Call_1);
                lemma_get_named(each(seq![a, b]), f);
                let all = each(seq![a, b])->List_0;
                assert(all[0] == a.formal() && all[1] == b.formal());
                assert(says_term(all[0], xs[0]) && says_term(all[1], xs[1]));
                lemma_get_gives(w, xs, false, s, v, name);
            }
            lemma_placed_worth(w, r, bare, s, child(v, name));
        }
        assert forall|w: World, s: Scope| gives_some(w, a, s) && gives_some(w, b, s) implies #[trigger] gives_some(w, r, s) by {
            let v = choose|v: Value| #[trigger] worth(w, a, s, v);
            let u = choose|u: Value| #[trigger] worth(w, b, s, u);
            let had = picks::had(v, u);
            assert(made_call(bare, means::Function::Get, seq![a, b])) by {
                assert forall|x: means::Term| #[trigger] says_term(bare.formal(), x) implies (x matches means::Term::Call(g, xs, false) && g is Get && crate::made::terms_say(each(seq![a, b]), xs)) by {
                    lemma_get_named(each(seq![a, b]), x->Call_0);
                }
            }
            picks::lemma_had(w.env, v, u);
            lemma_call_worth(w, bare, means::Function::Get, seq![a, b], s, seq![v, u], had);
            lemma_placed_worth(w, r, bare, s, had);
        }
    }
    r
}

/// `$m` and the digits of `n`: the element of the `n`th level of `any` or `all`.
#[verus_spec(r =>
    ensures
        r@ == "$m"@ + decimal_text(n as nat),
)]
fn element_of_level(n: usize) -> String {
    let mut out = "$m".to_owned();
    decimal(n as u64, &mut out);
    out
}

verus! {

/// The name of the element of the level at `n`, of the outermost at 0.
pub(super) open spec fn element_name(n: int) -> Seq<char> {
    "$m"@ + decimal_text((n + 1) as nat)
}

/// The steps behind the last repeated field: all of them where there is none.
pub(super) open spec fn since_list(steps: Seq<Step>) -> Seq<Step>
    decreases steps.len(),
{
    if steps.len() == 0 || is_a_list(steps.last()) {
        Seq::empty()
    } else {
        since_list(steps.drop_last()).push(steps.last())
    }
}

/// The steps cut behind each repeated field: what each level of `any` or `all`
/// reads, the first from the event and each next one from the element above.
pub(super) open spec fn level_parts(steps: Seq<Step>) -> Seq<Seq<Step>>
    decreases steps.len(),
{
    if steps.len() == 0 {
        Seq::empty()
    } else if is_a_list(steps.last()) {
        level_parts(steps.drop_last()).push(since_list(steps.drop_last()).push(steps.last()))
    } else {
        level_parts(steps.drop_last())
    }
}

/// There is a level for each repeated field, and where there is none, nothing is
/// cut.
pub(super) proof fn lemma_level_parts(steps: Seq<Step>)
    ensures
        level_parts(steps).len() == lists_in(all_said(steps)),
        level_parts(steps).len() == 0 ==> since_list(steps) == steps,
        steps.len() > 0 && is_a_list(steps.last()) && level_parts(steps).len() == 1 ==> level_parts(
            steps,
        )[0] == steps,
    decreases steps.len(),
{
    if steps.len() == 0 {
        assert(all_said(steps) =~= Seq::empty());
        assert(since_list(steps) =~= steps);
    } else {
        let before = steps.drop_last();
        lemma_level_parts(before);
        assert(all_said(steps).drop_last() =~= all_said(before));
        assert(all_said(steps).last() == said(steps.last()));
        assert(before.push(steps.last()) =~= steps);
    }
}

} // verus!
/// A value, or an empty list where there is none.
#[verus_spec(r =>
    ensures
        plainly(r.formal()),
        forall|w: World, s: Scope, v: Value| #[trigger] worth(w, value, s, v) ==> worth(w, r, s, or_none(v)),
)]
pub(super) fn or_empty(value: Term, at: ByteSpan) -> Term {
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
/// Only a path of fields is proved, and that any has some value: what a place and a key read
/// is pending (#5246).
#[verus_spec(r =>
    ensures
        answers(r),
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
        assert forall|w: World, s: Scope| #[trigger] gives_some(w, value, s) by {
            lemma_plain_gives(w, means::Term::Field(column@, None), s, cell_of(s, column@));
            assert(worth(w, bare, s, cell_of(s, column@)));
            lemma_placed_worth(w, value, bare, s, cell_of(s, column@));
        }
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
            answers(value),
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
#[verus_spec(r =>
    ensures
        plainly(r.formal()),
        forall|w: World, s: Scope, v: Value, u: Value|
            #![trigger worth(w, value, s, v), worth(w, time, s, u)]
            worth(w, value, s, v) && worth(w, time, s, u) ==> worth(w, r, s, or_floored(v, u)),
)]
fn or_seconds(value: Term, time: Term, at: ByteSpan) -> Term {
    proof_decl! { let ghost (given, of) = (value, time); }
    let typed = as_a(time, Kind::Time, Some(Duration::seconds(1)));
    proof_decl! { let ghost typed_bare = typed; }
    let typed = typed.at(at, &[]);
    proof_decl! { let ghost typed_at = typed; }
    let counted = count(typed, Duration::seconds(1), Fraction::Floor);
    proof_decl! { let ghost counted_bare = counted; }
    let seconds = counted.at(at, &[]);
    proof_decl! { let ghost counted_at = seconds; }
    let made = or_else(value, seconds);
    proof_decl! { let ghost bare = made; }
    let r = made.at(at, &[]);
    proof! {
        assert forall|w: World, s: Scope, v: Value, u: Value|
            #![trigger worth(w, given, s, v), worth(w, of, s, u)]
            worth(w, given, s, v) && worth(w, of, s, u) implies worth(w, r, s, or_floored(v, u)) by {
            let time_v = as_kind(u, Kind::Time, Some(1_000_000_000int));
            let floored = number::cast(time_v, Kind::Int, Some(1_000_000_000int), Fraction::Floor);
            assert(worth(w, typed_bare, s, time_v));
            lemma_placed_worth(w, typed_at, typed_bare, s, time_v);
            assert(worth(w, counted_bare, s, floored));
            lemma_placed_worth(w, counted_at, counted_bare, s, floored);
            assert(worth(w, bare, s, or_floored(v, u)));
            lemma_placed_worth(w, r, bare, s, or_floored(v, u));
        }
    }
    r
}

/// [`value_of`] for the steps behind a path's last list: of the `seconds` of a
/// time (`timed`), also that time's.
///
/// As there, only a path of fields is proved.
#[verus_spec(r =>
    ensures
        !timed ==> answers(r),
        all_fields(steps@) && (!timed || steps@.len() == 0) ==> plainly(r.formal()) && forall|w: World, s: Scope|
            #![trigger worth(w, r, s, cell_of(s, column_read(text_there(element), all_said(steps@))))]
            worth(w, r, s, cell_of(s, column_read(text_there(element), all_said(steps@)))),
        all_fields(steps@) && timed && steps@.len() > 0 ==> plainly(r.formal()) && forall|w: World, s: Scope|
            #![trigger worth(w, r, s, seconds_read(s, text_there(element), steps@))]
            worth(w, r, s, seconds_read(s, text_there(element), steps@)),
)]
fn value_behind(element: Option<&str>, steps: &[Step], timed: bool, at: ByteSpan) -> Term {
    let value = value_of(element, steps, at);
    if !timed || steps.is_empty() {
        return value;
    }
    let above = slice_subrange(steps, 0, steps.len() - 1);
    let time = value_of(element, above, at);
    proof_decl! { let ghost (given, of) = (value, time); }
    let r = or_seconds(value, time, at);
    proof! {
        if all_fields(steps@) {
            assert(above@ =~= steps@.take(steps@.len() - 1));
            assert(all_fields(above@));
            assert forall|w: World, s: Scope| #[trigger] worth(w, r, s, seconds_read(s, text_there(element), steps@)) by {
                assert(worth(w, given, s, cell_of(s, column_read(text_there(element), all_said(steps@)))));
                assert(worth(w, of, s, cell_of(s, column_read(text_there(element), all_said(above@)))));
            }
        }
    }
    r
}

/// The same behind a value: each step into it, one behind the other.
///
/// Only a path of fields is proved.
#[verus_spec(r =>
    ensures
        all_fields(steps@) && !timed ==> (plainly(base.formal()) || steps@.len() > 0 ==> plainly(r.formal()))
            && forall|w: World, s: Scope, v: Value| #[trigger] worth(w, base, s, v)
                ==> worth(w, r, s, under_keys(v, names_typed(steps@))),
        all_fields(steps@) && timed ==> (plainly(base.formal()) || steps@.len() > 0 ==> plainly(r.formal()))
            && forall|w: World, s: Scope, v: Value| #[trigger] worth(w, base, s, v)
                ==> worth(w, r, s, seconds_under(v, names_typed(steps@))),
)]
pub(super) fn steps_into(base: Term, steps: &[Step], timed: bool, at: ByteSpan) -> Term {
    proof_decl! { let ghost given = base; }
    let mut value = base;
    let mut i = 0;
    proof! {
        assert(names_typed(steps@).take(0) =~= Seq::<Seq<char>>::empty());
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= steps@.len(),
            all_fields(steps@) ==> (plainly(given.formal()) || i > 0 ==> plainly(value.formal())),
            all_fields(steps@) && (!timed || i < steps@.len() || i == 0) ==> forall|w: World, s: Scope, v: Value| #[trigger] worth(w, given, s, v)
                ==> worth(w, value, s, under_keys(v, names_typed(steps@).take(i as int))),
            all_fields(steps@) && timed && i == steps@.len() && i > 0 ==> forall|w: World, s: Scope, v: Value| #[trigger] worth(w, given, s, v)
                ==> worth(w, value, s, seconds_under(v, names_typed(steps@))),
        decreases steps@.len() - i,
    ))]
    while i < steps.len() {
        proof_decl! { let ghost before = value; }
        let time = if timed && i + 1 == steps.len() {
            Some(value.again())
        } else {
            None
        };
        value = step_into(value, &steps[i], at);
        proof_decl! { let ghost stepped = value; }
        proof! {
            if all_fields(steps@) {
                let names = names_typed(steps@);
                assert(steps@[i as int] is Field);
                assert(names.take(i + 1).drop_last() =~= names.take(i as int));
                assert(names.take(i + 1).last() == names[i as int]);
                assert forall|w: World, s: Scope, v: Value| #[trigger] worth(w, given, s, v)
                    implies worth(w, stepped, s, under_keys(v, names.take(i + 1))) by {
                    assert(worth(w, before, s, under_keys(v, names.take(i as int))));
                }
            }
        }
        proof! {
            if time is None && all_fields(steps@) && timed {
                assert(i + 1 < steps@.len());
            }
        }
        if let Some(time) = time {
            proof_decl! { let ghost of = time; }
            value = or_seconds(value, time, at);
            proof! {
                if all_fields(steps@) {
                    let names = names_typed(steps@);
                    assert(names.take(i + 1) =~= names);
                    assert(names.take(i as int) =~= names.drop_last());
                    assert forall|w: World, s: Scope, v: Value| #[trigger] worth(w, given, s, v)
                        implies worth(w, value, s, seconds_under(v, names)) by {
                        assert(worth(w, stepped, s, under_keys(v, names.take(i + 1))));
                        assert(worth(w, of, s, under_keys(v, names.take(i as int))));
                    }
                }
            }
        }
        i += 1;
    }
    proof! {
        assert(names_typed(steps@).take(steps@.len() as int) =~= names_typed(steps@));
        if steps@.len() == 0 {
            assert(names_typed(steps@) =~= Seq::<Seq<char>>::empty());
        }
    }
    value
}

/// What the event itself has of a path, before anything is unnested: of a field below a
/// repeated one, the value of each element that has it.
#[verus_spec(r =>
    ensures
        all_fields(path.steps@) && !path.timed ==> plainly(r.formal()) && forall|w: World, s: Scope|
            #![trigger worth(w, r, s, cell_of(s, written_as(all_said(path.steps@))))]
            worth(w, r, s, cell_of(s, written_as(all_said(path.steps@)))),
)]
fn of_event(path: &Path, at: ByteSpan) -> Term {
    if path.timed {
        return seconds_of_event(path, at);
    }
    let r = value_behind(None, path.steps.as_slice(), false, at);
    proof! {
        if all_fields(path.steps@) {
            assert forall|w: World, s: Scope| #[trigger] worth(w, r, s, cell_of(s, written_as(all_said(path.steps@)))) by {
                assert(worth(w, r, s, cell_of(s, column_read(None, all_said(path.steps@)))));
            }
        }
    }
    r
}

/// The same of the seconds of a time: where no field is repeated, the column, else the whole
/// seconds of the time above it; below repeated fields, that of each element of the list.
#[verus_spec(r =>
    ensures
        all_fields(path.steps@) ==> forall|w: World, s: Scope|
            #![trigger worth(w, r, s, seconds_listed(s, path.steps@))]
            worth(w, r, s, seconds_listed(s, path.steps@)),
)]
fn seconds_of_event(path: &Path, at: ByteSpan) -> Term {
    let mut n = path.steps.len();
    proof! { assert(path.steps@.take(n as int) =~= path.steps@); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n <= path.steps@.len(),
            last_list(path.steps@) == last_list(path.steps@.take(n as int)),
        ensures
            n <= path.steps@.len(),
            last_list(path.steps@) == n - 1,
        decreases n,
    ))]
    while n > 0 && !matches!(path.steps[n - 1], Step::Field { repeated: true, .. }) {
        proof! {
            assert(path.steps@.take(n as int).drop_last() =~= path.steps@.take(n - 1));
            assert(path.steps@.take(n as int).last() == path.steps@[n - 1]);
        }
        n -= 1;
    }
    if n == 0 {
        let r = value_behind(None, path.steps.as_slice(), true, at);
        proof! {
            if all_fields(path.steps@) {
                assert forall|w: World, s: Scope| #[trigger] worth(w, r, s, seconds_listed(s, path.steps@)) by {
                    if path.steps@.len() == 0 {
                        assert(worth(w, r, s, cell_of(s, column_read(text_there(None), all_said(path.steps@)))));
                    } else {
                        assert(worth(w, r, s, seconds_read(s, text_there(None), path.steps@)));
                    }
                }
            }
        }
        return r;
    }
    let lists = slice_subrange(path.steps.as_slice(), 0, n);
    let rest = slice_subrange(path.steps.as_slice(), n, path.steps.len());
    let head = value_of(None, lists, at);
    proof_decl! { let ghost head_read = head; }
    let all = or_empty(head, at);
    let element = Term::element("$value");
    proof_decl! { let ghost bare = element; }
    let element = element.at(at, &[]);
    proof_decl! { let ghost placed = element; }
    let value = steps_into(element, rest, true, at);
    proof_decl! { let ghost read = value; }
    let made = mapped(all, "$value", value);
    proof_decl! { let ghost bare_list = made; }
    let r = made.at(at, &[]);
    proof! {
        if all_fields(path.steps@) {
            assert(lists@ =~= path.steps@.take(n as int));
            assert(rest@ =~= path.steps@.skip(n as int));
            assert(all_fields(lists@));
            assert(all_fields(rest@));
            assert forall|w: World, s: Scope| #[trigger] worth(w, r, s, seconds_listed(s, path.steps@)) by {
                let column = written_as(all_said(lists@));
                assert(column_read(text_there(None), all_said(lists@)) == column);
                assert(worth(w, head_read, s, cell_of(s, column)));
                let v = or_none(cell_of(s, column));
                assert(worth(w, all, s, v));
                let behind = names_typed(rest@);
                let f = |x: Value| seconds_under(x, behind);
                assert forall|i: int| !(v is Missing) && 0 <= i < listed(v).len() implies worth(
                    w,
                    value,
                    s.element(0, "$value"@, #[trigger] listed(v)[i]),
                    f(listed(v)[i]),
                ) by {
                    let x = listed(v)[i];
                    lemma_element_read(w, s, bare, placed, x);
                    assert(worth(w, read, s.element(0, "$value"@, x), seconds_under(x, behind)));
                }
                lemma_mapped_worth(w, bare_list, all, "$value"@, value, s, v, f);
                lemma_placed_worth(w, r, bare_list, s, over_each(v, f));
                assert(over_each(v, f) == seconds_listed(s, path.steps@));
            }
        }
    }
    r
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
    /// The column of the outermost list, where there is a level.
    pub column: Option<String>,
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

/// Whether some repeated field is.
pub(super) open spec fn unnests_some(self) -> bool {
    exists|d: int| 0 <= d < self.depths@.len() && (#[trigger] self.depths@[d]).1@.len() > 0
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

/// Whether what it sets and unnests is still a layout where it was one
/// ([`super::laid`]), and unnests what it did.
pub(super) open spec fn stays_laid(self, was: Self) -> bool {
    &&& self.source == was.source
    &&& opens_more(self.depths@, was.depths@)
    &&& opens_more_none(self.depths@, was.depths@)
    &&& forall|d: int| 0 <= d < was.depths@.len() ==> #[trigger] self.depths@[d] == was.depths@[d]
    &&& laid_out(was.depths@, message_at(self.source)) ==> laid_out(
        self.depths@,
        message_at(self.source),
    )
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

    #[verus_spec(r =>
        ensures
            r.source == source,
            r.var@ == var@,
            r.shown@ == super::started::shown_as(var@),
            r.right(),
            laid_out(r.depths@, message_at(source)),
            opens_for(r.depths@, message_at(source), Seq::empty()),
    )]
    pub(super) fn new(var: &str, source: Source, at: ByteSpan) -> Self {
        let shown = if var.is_empty() { "events" } else { var };
        let made = Self {
            var: var.to_owned(),
            shown: shown.to_owned(),
            source,
            at,
            depths: vec![(Vec::new(), Vec::new())],
            table: Names::none(),
            zeros: Vec::new(),
        };
        proof! { lemma_nothing_laid(made.depths@, message_at(source)); }
        made
    }

    /// Room for a depth.
    #[verus_spec(
        ensures
            depth < final(self).depths@.len(),
            final(self).keeps(*old(self)),
            final(self).stays_right(*old(self)),
            final(self).stays_laid(*old(self)),
            sets_same(final(self).depths@, old(self).depths@),
    )]
    fn deepen(&mut self, depth: usize) {
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                self.keeps(*old(self)),
                self.stays_right(*old(self)),
                self.stays_laid(*old(self)),
                sets_same(self.depths@, old(self).depths@),
            decreases depth + 1 - self.depths@.len(),
        ))]
        while self.depths.len() <= depth {
            proof_decl! { let ghost before = *self; }
            self.depths.push((Vec::new(), Vec::new()));
            proof! {
                lemma_deeper(before.depths@, self.depths@, message_at(self.source));
                lemma_deeper_same(self.depths@, before.depths@);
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
            opens_more(final(self).depths@, old(self).depths@),
            opens_more_none(final(self).depths@, old(self).depths@),
            sets_at(final(self).depths@, depth as int, name@),
            has_set(final(self).depths@, old(self).depths@, depth as int, name@, term),
            forall|r: Reading| laid_out(old(self).depths@, message_at(old(self).source)) && #[trigger]
                set_ready(old(self).depths@, message_at(old(self).source), depth as int, r, name@, term)
                    ==> laid_out(final(self).depths@, message_at(old(self).source)),
            laid_out(old(self).depths@, message_at(old(self).source)) && beside(name@) && answers(term)
                ==> laid_out(final(self).depths@, message_at(old(self).source)),
    )]
    pub(super) fn set(&mut self, depth: usize, name: &str, term: Term) {
        self.deepen(depth);
        proof! { assert(old(self).right() ==> self.right()); }
        proof_decl! { let ghost deep = *self; }
        // The first term of a name at a depth stays.
        let mut k = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                k <= self.depths@[depth as int].0@.len(),
                depth < self.depths@.len(),
                self.keeps(*old(self)),
                old(self).right() ==> self.right(),
                *self == deep,
                deep.stays_laid(*old(self)),
                sets_same(deep.depths@, old(self).depths@),
            decreases self.depths@[depth as int].0@.len() - k,
        ))]
        while k < self.depths[depth].0.len() {
            if self.depths[depth].0[k].0.as_str() == name {
                proof! {
                    assert(self.depths@[depth as int].0@[k as int].0@ == name@);
                    assert(sets_at(self.depths@, depth as int, name@));
                    reveal(has_set);
                }
                return;
            }
            k += 1;
        }
        proof_decl! { let ghost before = *self; }
        proof_decl! { let ghost made = term; }
        self.depths[depth].0.push((name.to_owned(), term));
        proof! {
            reveal(has_set);
            lemma_set_one(self.depths@, before.depths@, depth as int, name@, made);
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
            assert(sets_at(self.depths@, d, name@));
            assert forall|e: int, list: Seq<Meant>| #[trigger] opens_at(before.depths@, e, list) implies opens_at(self.depths@, e, list) by {
                assert(self.depths@[e].1@ == before.depths@[e].1@);
            }
            let of = message_at(self.source);
            assert forall|e: int, list: Seq<Meant>| #[trigger] opens_at(self.depths@, e, list) implies opens_at(before.depths@, e, list) by {
                assert(self.depths@[e].1@ == before.depths@[e].1@);
            }
            assert forall|r: Reading| laid_out(old(self).depths@, of) && #[trigger]
                set_ready(old(self).depths@, of, d, r, name@, made) implies laid_out(self.depths@, of) by {
                assert(set_ready(before.depths@, of, d, r, name@, made));
                lemma_set_more(before.depths@, self.depths@, of, d, r, name@, made);
            }
            if laid_out(old(self).depths@, of) && beside(name@) && answers(made) {
                lemma_set_beside(before.depths@, self.depths@, of, d, name@, made);
            }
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
            opens_more(final(self).depths@, old(self).depths@),
            has_unnested(final(self).depths@, old(self).depths@, depth as int, list@, element@),
            forall|d: int, of: Seq<Meant>| #[trigger] opens_at(final(self).depths@, d, of)
                ==> opens_at(old(self).depths@, d, of) || element@ == element_of(of),
            forall|of: Seq<Meant>| laid_out(old(self).depths@, message_at(old(self).source)) && #[trigger]
                open_ready(old(self).depths@, message_at(old(self).source), depth as int, of, list@, element@)
                    ==> laid_out(final(self).depths@, message_at(old(self).source))
                        && opens_at(final(self).depths@, depth as int, of),
    )]
    fn unnest(&mut self, depth: usize, list: &str, element: &str) {
        self.deepen(depth);
        proof_decl! { let ghost deep = *self; }
        proof_decl! { let ghost typed = message_at(self.source); }
        proof! {
            assert forall|of: Seq<Meant>| #[trigger]
                open_ready(old(self).depths@, typed, depth as int, of, list@, element@)
                implies open_ready(self.depths@, typed, depth as int, of, list@, element@) by {
                let d = depth as int;
                assert(self.depths@[d] == old(self).depths@[d]);
            }
        }
        let mut k = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                k <= self.depths@[depth as int].1@.len(),
                depth < self.depths@.len(),
                self.keeps(*old(self)),
                self.stays_right(*old(self)),
                *self == deep,
                deep.stays_laid(*old(self)),
                typed == message_at(old(self).source),
                forall|of: Seq<Meant>| #[trigger]
                    open_ready(old(self).depths@, typed, depth as int, of, list@, element@)
                    ==> open_ready(self.depths@, typed, depth as int, of, list@, element@),
                forall|j: int| 0 <= j < k ==> (#[trigger] self.depths@[depth as int].1@[j]).0@ != list@,
                sets_same(deep.depths@, old(self).depths@),
            decreases self.depths@[depth as int].1@.len() - k,
        ))]
        while k < self.depths[depth].1.len() {
            if self.depths[depth].1[k].0.as_str() == list {
                proof! {
                    reveal(has_unnested);
                    assert(unnests_as(self.depths@, depth as int, list@, self.depths@[depth as int].1@[k as int].1@));
                    assert forall|of: Seq<Meant>| laid_out(old(self).depths@, typed) && #[trigger]
                        open_ready(old(self).depths@, typed, depth as int, of, list@, element@)
                        implies opens_at(self.depths@, depth as int, of) by {
                        lemma_open_there(self.depths@, typed, depth as int, of, list@, element@, k as int);
                    }
                }
                return;
            }
            k += 1;
        }
        proof_decl! { let ghost before = *self; }
        self.depths[depth]
            .1
            .push((list.to_owned(), element.to_owned()));
        proof! {
            reveal(has_unnested);
            lemma_unnest_one(self.depths@, before.depths@, depth as int, list@, element@);
            assert(self.depths@[0].0@ == before.depths@[0].0@);
            assert(self.stays_right(before));
            let d = depth as int;
            let n = before.depths@[d].1@.len() as int;
            assert(self.depths@[d].1@[n].1@ == element@);
            assert forall|e: int, of: Seq<Meant>| #[trigger] opens_at(before.depths@, e, of) implies opens_at(self.depths@, e, of) by {
                let j = choose|j: int| 0 <= j < before.depths@[e].1@.len()
                    && (#[trigger] before.depths@[e].1@[j]).1@ == element_of(of);
                assert(self.depths@[e].1@[j].1@ == element_of(of));
            }
            assert forall|e: int, of: Seq<Meant>| #[trigger] opens_at(self.depths@, e, of)
                implies opens_at(old(self).depths@, e, of) || element@ == element_of(of) by {
                let j = choose|j: int| 0 <= j < self.depths@[e].1@.len()
                    && (#[trigger] self.depths@[e].1@[j]).1@ == element_of(of);
                if !(e == d && j == n) {
                    assert(before.depths@[e].1@[j].1@ == element_of(of));
                    assert(opens_at(before.depths@, e, of));
                }
            }
            assert forall|of: Seq<Meant>| laid_out(old(self).depths@, typed) && #[trigger]
                open_ready(old(self).depths@, typed, d, of, list@, element@)
                implies laid_out(self.depths@, typed) && opens_at(self.depths@, d, of) by {
                lemma_open_more(before.depths@, self.depths@, typed, d, of, list@, element@);
            }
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
    #[verus_verify(spinoff_prover, rlimit(40))]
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
            forall|raw: Seq<Raw>| #[trigger]
                typed_as(path.steps@, path.zero, path.list, path.timed, own_root(old(self).source), raw)
                    && plain_raw(raw) && !path.timed
                    && whole_at_top(message_at(old(self).source), raw, whole)
                    && is_message(old(self).source) && profile.says().language == "yaral"@
                    && laid_out(old(self).depths@, message_at(old(self).source))
                    ==> laid_out(final(self).depths@, message_at(old(self).source))
                        && opens_those(
                            final(self).depths@,
                            old(self).depths@,
                            message_at(old(self).source),
                            under_of(raw),
                            read_so_far(message_at(old(self).source), under_of(raw), raw.len() as int, whole),
                        ),
            picks_beside(path.steps@, whole) && !path.timed && is_message(old(self).source)
                && profile.says().language == "yaral"@
                && laid_out(old(self).depths@, message_at(old(self).source))
                ==> laid_out(final(self).depths@, message_at(old(self).source))
                    && opens_more(final(self).depths@, old(self).depths@)
                    && opens_more_none(final(self).depths@, old(self).depths@),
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
        proof_decl! {
            let ghost root = own_root(self.source);
            let ghost of = message_at(self.source);
            let ghost as_plain = |raw: Seq<Raw>|
                typed_as(path.steps@, path.zero, path.list, path.timed, root, raw)
                    && plain_raw(raw) && !path.timed && whole_at_top(of, raw, whole)
                    && is_message(self.source) && profile.says().language == "yaral"@
                    && laid_out(self.depths@, of);
            let ghost plain = exists|raw: Seq<Raw>| #[trigger] as_plain(raw);
            let ghost raw = choose|raw: Seq<Raw>| #[trigger] as_plain(raw);
            let ghost under = raw.map_values(|step: Raw| step_of(step));
            let ghost aside = picks_beside(path.steps@, whole) && !path.timed && is_message(self.source)
                && profile.says().language == "yaral"@ && laid_out(self.depths@, of);
        }
        proof! {
            assert forall|x: Seq<Raw>| #[trigger]
                typed_as(path.steps@, path.zero, path.list, path.timed, root, x)
                    && plain_raw(x) && !path.timed && whole_at_top(of, x, whole)
                    && is_message(self.source) && profile.says().language == "yaral"@
                    && laid_out(self.depths@, of) implies plain by {
                assert(as_plain(x));
            }
            if plain {
                lemma_first_steps(root, raw, 0);
                assert(all.len() == path.steps@.len());
                assert forall|k: int| 0 <= k < all.len() implies ((#[trigger] all[k]) matches Said::Field(_, true)) == repeated_at(of, under, k) by {
                    lemma_first(under, k + 1);
                    lemma_walked_repeats(root, raw, k);
                }
                lemma_fields_are(root, path.steps@, raw, raw.len() as int);
                assert(path.steps@.take(raw.len() as int) =~= path.steps@);
            }
        }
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
                aside ==> from == 0 && *self == *old(self) && picks_beside(path.steps@, whole),
                element is None ==> depth == 0,
                element is Some ==> depth > 0,
                old(self).right() && is_message(old(self).source) && (exists|raw: Seq<Raw>| #[trigger]
                    typed_as(path.steps@, path.zero, path.list, path.timed, own_root(old(self).source), raw)
                        && reader_steps(raw.map_values(|step: Raw| step_of(step)))) ==> self.right(),
                self.source == old(self).source,
                of == message_at(self.source),
                root == own_root(self.source),
                of == start(root),
                plain ==> as_plain(raw) && all == walked(root, raw).steps && all.len() == raw.len()
                    && under == raw.map_values(|step: Raw| step_of(step)) && all_fields(path.steps@)
                    && laid_out(self.depths@, of),
                plain ==> typed_as(path.steps@, path.zero, path.list, path.timed, root, raw)
                    && plain_raw(raw) && !path.timed && whole_at_top(of, raw, whole)
                    && is_message(self.source) && profile.says().language == "yaral"@,
                plain ==> forall|k: int| 0 <= k < all.len() ==> ((#[trigger] all[k]) matches Said::Field(_, true)) == repeated_at(of, under, k),
                plain ==> from == last_open(of, under, read_so_far(of, under, i as int, whole))
                    && depth == depth_of(of, under, read_so_far(of, under, i as int, whole)),
                plain ==> opens_those(self.depths@, old(self).depths@, of, under, read_so_far(of, under, i as int, whole)),
                plain && from > 0 ==> opens_at(self.depths@, depth - 1, under.take(from as int)),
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
                proof! { assert(!aside); }
                let shown = written(slice_subrange(path.steps.as_slice(), 0, i + 1));
                proof! {
                    assert(all_said(path.steps@.subrange(0, i + 1)) =~= all.take(i + 1));
                }
                let column = if element.is_none() {
                    shown.as_str().to_owned()
                } else {
                    glued("$list.", shown.as_str(), "")
                };
                proof_decl! { let ghost list = under.take(i + 1); }
                proof! {
                    if plain {
                        assert(repeated_at(of, under, i as int));
                        lemma_list_on_way(of, under, i as int);
                        lemma_first_steps(root, raw, i + 1);
                        lemma_first_steps(root, raw, from as int);
                        lemma_list_column(of, list, depth as nat, shown@, column@);
                    }
                }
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
                proof! {
                    if plain {
                        let whole_list = whole_of(list);
                        let read = as_said(element);
                        assert(all_said(part@) =~= all.subrange(from as int, i + 1));
                        assert(all_fields(part@)) by {
                            assert forall|k: int| 0 <= k < part@.len() implies (#[trigger] part@[k]) is Field by {
                                assert(part@[k] == path.steps@[from + k]);
                            }
                        }
                        lemma_source_read(root, raw, whole_list, from as int, read);
                        assert(reading_right(of, value, whole_list)) by {
                            assert forall|q: super::meaning::asked::Asked, w: World, s: Scope|
                                #![trigger worth(w, value, s, filling(q, of, whole_list, cell_of(s, source_of(of, whole_list))))]
                                q.env == w.env implies worth(w, value, s, filling(q, of, whole_list, cell_of(s, source_of(of, whole_list)))) by {
                                assert(worth(w, found, s, cell_of(s, column_read(read, all_said(part@)))));
                            }
                        }
                        assert(set_ready(self.depths@, of, depth as int, whole_list, column@, value));
                    }
                }
                self.set(depth, column.as_str(), value);
                let made = glued("$element.", shown.as_str(), "");
                proof! {
                    reveal_strlit("");
                    assert(shown@ == written_as(all.take(i + 1)));
                    assert(made@ =~= "$element."@ + written_as(all.take(i + 1)));
                }
                proof! {
                    if plain {
                        assert(open_ready(self.depths@, of, depth as int, list, column@, made@));
                    }
                }
                proof_decl! { let ghost before = *self; }
                self.unnest(depth, column.as_str(), made.as_str());
                proof! {
                    if plain {
                        assert forall|d: int, one: Seq<Meant>| #[trigger] opens_at(self.depths@, d, one)
                            && is_list(of, one) && reader_steps(one)
                            implies opens_at(old(self).depths@, d, one)
                                || goes_through(of, seq![under], one, 0, one.len() - 1) && one.len() <= i + 1 by {
                            if !opens_at(before.depths@, d, one) {
                                lemma_element_unique(of, one, list);
                                assert(seq![under][0] == under);
                            }
                        }
                    }
                }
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
            let made = Term::field(name.as_str(), None);
            proof_decl! { let ghost bare = made; }
            let value = made.at(at, &[]);
            proof! {
                assert forall|w: World, s: Scope| #[trigger] worth(w, value, s, cell_of(s, name@)) by {
                    lemma_plain_gives(w, means::Term::Field(name@, None), s, cell_of(s, name@));
                    assert(worth(w, bare, s, cell_of(s, name@)));
                    lemma_placed_worth(w, value, bare, s, cell_of(s, name@));
                }
            }
            value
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
        proof! {
            if plain {
                let r = Reading { under, list };
                let n = raw.len() as int;
                let steps = as_said(element);
                lemma_first_steps(root, raw, n);
                lemma_first_steps(root, raw, from as int);
                assert(all.take(n) =~= all);
                assert(under.take(n) =~= under);
                assert(all_said(rest@) =~= all.subrange(from as int, n));
                assert(all_fields(rest@)) by {
                    assert forall|k: int| 0 <= k < rest@.len() implies (#[trigger] rest@[k]) is Field by {
                        assert(rest@[k] == path.steps@[from + k]);
                    }
                }
                assert(all.last() == all[n - 1]);
                assert(ends_repeated(all) == repeated_at(of, under, n - 1));
                lemma_last_open(of, under, n);
                lemma_last_open(of, under, n - 1);
                lemma_source_read(root, raw, r, from as int, steps);
                assert(name@ == column_of(of, r));
                assert(reading_right(of, value, r)) by {
                    assert forall|q: super::meaning::asked::Asked, w: World, s: Scope|
                        #![trigger worth(w, value, s, filling(q, of, r, cell_of(s, source_of(of, r))))]
                        q.env == w.env implies worth(w, value, s, filling(q, of, r, cell_of(s, source_of(of, r)))) by {
                        let cell = cell_of(s, source_of(of, r));
                        if !last {
                            assert(worth(w, read, s, cell_of(s, column_read(steps, all_said(rest@)))));
                        }
                        assert(worth(w, read, s, cell));
                        lemma_zero_is(q, w, path.zero, typed_after(of, under));
                        if let Some(z) = filler {
                            let none = stand_in(w, list, path.zero);
                            assert(worth(w, z, s, none));
                            assert(worth(w, value, s, if cell is Missing { none } else { cell }));
                        }
                    }
                }
                assert(set_ready(self.depths@, of, depth as int, r, name@, value));
            }
        }
        proof! {
            if aside {
                let k = choose|k: int| 0 <= k < path.steps@.len() && !((#[trigger] path.steps@[k]) is Field);
                assert(all[k] == said(path.steps@[k]));
                lemma_written_beside(all, k);
                if let Some(z) = filler {
                    assert forall|w: World, s: Scope| #[trigger] gives_some(w, value, s) by {
                        assert(gives_some(w, read, s));
                        let v = choose|v: Value| #[trigger] worth(w, read, s, v);
                        assert(worth(w, z, s, stand_in(w, list, path.zero)));
                        assert(worth(w, value, s, if v is Missing { stand_in(w, list, path.zero) } else { v }));
                    }
                }
                assert(answers(value));
            }
        }
        self.set(depth, name.as_str(), value);
        proof! {
            assert forall|x: Seq<Raw>| plain && #[trigger]
                typed_as(path.steps@, path.zero, path.list, path.timed, root, x) && plain_raw(x)
                implies under_of(x) == under && x.len() == raw.len() by {
                lemma_one_path(root, x, raw);
                assert(under_of(x).len() == x.len());
            }
        }
        name
    }
}

verus! {

/// Whether the first `n` steps are the fields before the first step that is no field.
pub(super) open spec fn fields_lead(steps: Seq<Step>, n: int) -> bool {
    &&& 0 <= n <= steps.len()
    &&& forall|k: int| 0 <= k < n ==> #[trigger] steps[k] is Field
    &&& n < steps.len() ==> !(steps[n] is Field)
}

} // verus!

impl Input {
    /// The column of a map or a repeated field in the event itself, before
    /// anything is unnested: of a field below a repeated one, all its values.
    /// A map that is not there is left as it is.
    #[verus_verify]
    #[verus_spec(r =>
        ensures
            input_grows(*old(self), *final(self)),
            final(self).sets(r@),
            r@ == "$whole."@ + written_as(all_said(path.steps@)),
    )]
    pub(super) fn whole(&mut self, path: &Path, at: ByteSpan) -> String {
        let mut name = String::from_str("$whole.");
        name.push_str(written(path.steps.as_slice()).as_str());
        let mut value = of_event(path, at);
        if path.repeats() {
            value = call("coalesce", vec![value, empty_list()]).at(at, &[]);
        }
        proof_decl! { let ghost before = *self; }
        self.set(0, name.as_str(), value);
        proof! {
            assert forall|other: Seq<char>| #[trigger] has(before, other) implies has(*self, other) by {
                if !(self.source is Stage) {
                    assert(before.sets(other));
                    assert(self.keeps(before));
                }
            }
        }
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
            old(self).source is Graph ==> exists|n: int|
                #[trigger] fields_lead(steps@, n) && forall|other: Seq<char>| #[trigger]
                    final(self).table.has(other) == (other == written_as(all_said(steps@.take(n)))
                        || old(self).table.has(other)),
    )]
    fn ask_graph(&mut self, steps: &[Step]) {
        if matches!(self.source, Source::Graph) {
            let mut plain = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    plain <= steps@.len(),
                    forall|k: int| 0 <= k < plain ==> #[trigger] steps@[k] is Field,
                decreases steps@.len() - plain,
            ))]
            while plain < steps.len() && matches!(steps[plain], Step::Field { .. }) {
                plain += 1;
            }
            self.table.insert(written(slice_subrange(steps, 0, plain)));
            proof! {
                assert(steps@.take(plain as int) =~= steps@.subrange(0, plain as int));
                assert(fields_lead(steps@, plain as int));
            }
        }
    }

    /// The column of the outermost list of a path, before anything is unnested: the
    /// one that [`Self::quantified`] reads. Nothing where no field of it is repeated.
    #[verus_verify]
    #[verus_spec(r =>
        ensures
            input_grows(*old(self), *final(self)),
            ends_repeated(all_said(path.steps@)) && lists_last(all_said(path.steps@)) ==> (r matches Some(name)
                && name@ == written_as(all_said(path.steps@)) && final(self).sets(name@)),
            forall|k: int| #[trigger] is_first_list(path.steps@, k) && k < path.steps@.len()
                ==> (r matches Some(name) && name@ == written_as(all_said(path.steps@).take(k + 1)) && final(self).sets(name@)),
    )]
    pub(super) fn outer(&mut self, path: &Path, at: ByteSpan) -> Option<String> {
        let i = first_list(path.steps.as_slice());
        proof! {
            let steps = all_said(path.steps@);
            if ends_repeated(steps) && lists_last(steps) {
                assert(steps.last() == said(path.steps@[path.steps@.len() - 1]));
                if i < path.steps@.len() {
                    assert(steps[i as int] == said(path.steps@[i as int]));
                }
                assert(steps.take(steps.len() as int) =~= steps);
            }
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
            assert(all_said(part@) =~= all_said(path.steps@).take(i + 1));
        }
        Some(shown)
    }

    /// The column of the list that a function of arrays takes for a field below
    /// a repeated one: one value for each element of the event's own lists, with
    /// the zero value where an element lacks the field. A place or a key below
    /// the last repeated field picks within each element. Nothing where no
    /// repeated field stands above the last one, or where a place or a key sits
    /// between two repeated fields.
    #[verus_verify]
    #[verus_spec(r =>
        ensures
            input_grows(*old(self), *final(self)),
            (forall|i: int| 0 <= i < path.open@.len() && i + 1 < path.steps@.len() ==> !#[trigger] path.open@[i])
                ==> r is None,
    )]
    pub(super) fn values_below(
        &mut self,
        profile: &Profile,
        path: &Path,
        at: ByteSpan,
    ) -> Option<String> {
        let mut first = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                first <= path.open@.len(),
            decreases path.open@.len() - first,
        ))]
        while first < path.open.len() && !path.open[first] {
            first += 1;
        }
        if first >= path.open.len() || first >= path.steps.len() || path.steps.len() - first == 1 {
            return None;
        }
        let (name, list) = path.values(profile, first, at)?;
        self.ask_graph(slice_subrange(path.steps.as_slice(), 0, first + 1));
        self.zeros.push((name.clone(), empty_list()));
        proof_decl! { let ghost zeroed = *self; }
        self.set(0, name.as_str(), list);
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
        Some(name)
    }

    /// The column that has each value of several fields in a copy of the event
    /// of its own: `group(principal.ip, target.ip)`.
    #[verus_verify]
    #[verus_spec(r =>
        ensures
            r@ == "$element."@ + group_text_of(names_of(of@)),
            input_grows(*old(self), *final(self)),
            of@.len() > 0 && !(of@[0].zero is Message) && !(of@[0].zero is EnumOpen) ==> final(self).sets(r@),
            gathered_right(*old(self), *final(self), profile.says().language, of@),
    )]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(clippy::too_many_lines, reason = "one loop, with its invariants")
    )]
    pub(super) fn gathered(&mut self, profile: &Profile, of: &[Path], at: ByteSpan) -> String {
        let named = matches!(self.source, Source::Events);
        proof_decl! {
            let ghost was = *self;
            let ghost all_proved = profile.says().language == "yaral"@ && forall|i: int| 0 <= i < of@.len() ==> reads_fields(#[trigger] of@[i], named);
        }
        let mut lists: Vec<Term> = Vec::new();
        let mut shown = "group(".to_owned();
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= of@.len(),
                lists@.len() == i,
                shown@ == "group("@ + between(names_of(of@).take(i as int)),
                all_proved ==> profile.says().language == "yaral"@ && forall|i: int| 0 <= i < of@.len() ==> reads_fields(#[trigger] of@[i], named),
                all_proved ==> forall|w: World, s: Scope, k: int|
                    #![trigger worth(w, lists@[k], s, given_by(w, s, of@[k]))]
                    0 <= k < i ==> worth(w, lists@[k], s, given_by(w, s, of@[k])),
            decreases of@.len() - i,
        ))]
        while i < of.len() {
            proof_decl! { let ghost (before, so_far) = (lists@, shown@); }
            let one = gathered_of(profile, &of[i], named, at);
            lists.push(one);
            if i > 0 {
                shown.push_str(", ");
            }
            shown.push_str(written(of[i].steps.as_slice()).as_str());
            proof! {
                let names = names_of(of@);
                assert(names.take(i + 1).drop_last() =~= names.take(i as int));
                assert(names.take(i + 1).last() == names[i as int]);
                if i == 0 {
                    assert(names.take(0) =~= Seq::<Seq<char>>::empty());
                }
                assert(shown@ =~= "group("@ + between(names.take(i + 1)));
                if all_proved {
                    assert(reads_fields(of@[i as int], named));
                    assert forall|w: World, s: Scope, k: int|
                        #![trigger worth(w, lists@[k], s, given_by(w, s, of@[k]))]
                        0 <= k < i + 1 implies worth(w, lists@[k], s, given_by(w, s, of@[k])) by {
                        if k < i {
                            assert(lists@[k] == before[k]);
                            assert(worth(w, before[k], s, given_by(w, s, of@[k])));
                        }
                    }
                }
            }
            i += 1;
        }
        shown.push(')');
        let list = glued("$list.", shown.as_str(), "");
        let element = glued("$element.", shown.as_str(), "");
        proof_decl! { let ghost given = lists@; }
        let all = all_once(profile, lists, at);
        proof! {
            reveal(has_set);
            reveal(has_unnested);
            reveal_strlit("");
            assert(names_of(of@).take(of@.len() as int) =~= names_of(of@));
            reveal_strlit(")");
            assert(shown@ =~= group_text_of(names_of(of@)));
            assert(element@ =~= "$element."@ + shown@);
            assert(list@ =~= "$list."@ + shown@);
            if all_proved {
                assert forall|w: World, s: Scope| #[trigger] worth(w, all, s, Value::List(gathered_items(w, s, of@))) by {
                    let values = Seq::new(of@.len(), |i: int| given_by(w, s, of@[i]));
                    assert forall|k: int| 0 <= k < given.len() implies worth(w, #[trigger] given[k], s, values[k]) by {
                        assert(worth(w, given[k], s, given_by(w, s, of@[k])));
                    }
                    assert(all_worth(w, given, s, values));
                }
                assert(lists_all(all, of@));
            }
        }
        proof_decl! { let ghost listing = all; }
        self.set(0, list.as_str(), all);
        proof_decl! { let ghost first = *self; }
        proof! { reveal(has_set); assert(!sets_at(was.depths@, 0, list@) ==> sets_term(first.depths@, 0, list@, listing)); }
        self.unnest(0, list.as_str(), element.as_str());
        proof_decl! { let ghost second = *self; }
        proof! {
            reveal(has_set);
            reveal(has_unnested);
            assert(!sets_at(was.depths@, 0, list@) ==> sets_term(second.depths@, 0, list@, listing));
            assert(!sets_at(was.depths@, 1, element@) ==> !sets_at(second.depths@, 1, element@));
        }
        let made = Term::field(element.as_str(), None);
        proof_decl! { let ghost bare = made; }
        let value = made.at(at, &[]);
        proof! {
            assert forall|w: World, s: Scope| #[trigger] worth(w, value, s, cell_of(s, element@)) by {
                lemma_plain_gives(w, means::Term::Field(element@, None), s, cell_of(s, element@));
                assert(worth(w, bare, s, cell_of(s, element@)));
                lemma_placed_worth(w, value, bare, s, cell_of(s, element@));
            }
        }
        proof_decl! { let ghost read = value; }
        let zero = if of.is_empty() {
            None
        } else {
            of[0].zero.term(profile)
        };
        if let Some(zero) = zero {
            proof_decl! { let ghost none = zero; }
            self.zeros.push((element.as_str().to_owned(), zero.again()));
            proof_decl! { let ghost zeroed = *self; }
            let made = or_else(value, zero);
            proof_decl! { let ghost bare = made; }
            let value = made.at(at, &[]);
            proof! {
                if profile.says().language == "yaral"@ {
                    assert forall|w: World, s: Scope| #[trigger] worth(w, value, s, filled(w, false, of@[0].zero, cell_of(s, element@))) by {
                        let cell = cell_of(s, element@);
                        let v = if cell is Missing { zero_value(w, of@[0].zero) } else { cell };
                        assert(worth(w, read, s, cell));
                        assert(worth(w, none, s, zero_value(w, of@[0].zero)));
                        assert(worth(w, bare, s, v));
                        lemma_placed_worth(w, value, bare, s, v);
                    }
                    assert(one_or_zero(value, element@, of@[0].zero));
                }
                assert(zeroed.depths == second.depths);
                assert forall|name: Seq<char>| #[trigger] second.sets(name) implies zeroed.sets(name) by {
                    let (d, k) = choose|d: int, k: int|
                        0 <= d < second.depths@.len() && 0 <= k < second.depths@[d].0@.len()
                            && (#[trigger] second.depths@[d].0@[k]).0@ == name;
                    assert(zeroed.depths@[d].0@[k].0@ == name);
                }
            }
            proof_decl! { let ghost last = value; }
            self.set(1, element.as_str(), value);
            proof! {
                reveal(has_set);
                assert(!sets_at(was.depths@, 1, element@) ==> sets_term(self.depths@, 1, element@, last));
                assert(!sets_at(was.depths@, 0, list@) ==> sets_term(self.depths@, 0, list@, listing));
            }
        }
        proof! {
            reveal(has_unnested);
            let (l, e) = ("$list."@ + group_text_of(names_of(of@)), "$element."@ + group_text_of(names_of(of@)));
            assert(l == list@ && e == element@);
            if all_proved {
                assert(lists_all(listing, of@));
                assert(!sets_at(was.depths@, 0, l) ==> sets_term(self.depths@, 0, l, listing));
                assert((forall|e: Seq<char>| !#[trigger] unnests_as(was.depths@, 0, l, e)) ==> unnests_as(self.depths@, 0, l, e)) by {
                    assert(forall|e: Seq<char>| #[trigger] unnests_as(first.depths@, 0, l, e) ==> unnests_as(was.depths@, 0, l, e));
                }
            }
            assert(named == (was.source is Events));
        }
        element
    }

    /// The lists and the value that `any` or `all` of a path looks at, over
    /// the event's own lists: one level for each repeated field, its element
    /// called `$m1`, `$m2` and so on. The outermost list is a column of the
    /// input, set to the field or an empty list; a list below is what the steps
    /// behind the level above read in that level's element, or an empty list. The
    /// value is the innermost element where the last step is repeated.
    #[verus_verify]
    #[verus_spec(r =>
        ensures
            input_grows(*old(self), *final(self)),
            r.levels@.len() == level_parts(path.steps@).len(),
            r.column is Some <==> r.levels@.len() > 0,
            r.column matches Some(name) ==> name@ == written_as(all_said(level_parts(path.steps@)[0]))
                && final(self).sets(name@),
            forall|n: int| 0 <= n < r.levels@.len() ==> (#[trigger] r.levels@[n]).1@ == element_name(n),
            forall|n: int| 0 < n < r.levels@.len() && all_fields(level_parts(path.steps@)[n]) ==> forall|w: World, s: Scope, v: Value|
                s.elements.contains_pair(element_name(n - 1), v) ==> #[trigger] worth(
                    w,
                    (#[trigger] r.levels@[n]).0,
                    s,
                    or_none(under_keys(v, names_typed(level_parts(path.steps@)[n]))),
                ),
            r.levels@.len() > 0 && since_list(path.steps@).len() == 0 ==> forall|w: World, s: Scope, v: Value|
                s.elements.contains_pair(element_name(r.levels@.len() - 1), v) ==> #[trigger] worth(w, r.leaf, s, v),
    )]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(clippy::too_many_lines, reason = "one walk, with its proof")
    )]
    pub(super) fn quantified(
        &mut self,
        profile: &Profile,
        path: &Path,
        at: ByteSpan,
    ) -> Quantified {
        let mut parts: Vec<&[Step]> = Vec::new();
        let mut from = 0;
        let mut i = 0;
        proof! {
            assert(path.steps@.take(0) =~= Seq::empty());
            assert(since_list(path.steps@.take(0)) =~= path.steps@.subrange(0, 0));
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                from <= i <= path.steps@.len(),
                parts@.len() <= i,
                parts@.len() == level_parts(path.steps@.take(i as int)).len(),
                forall|n: int| 0 <= n < parts@.len() ==> (#[trigger] parts@[n])@ == level_parts(path.steps@.take(i as int))[n],
                since_list(path.steps@.take(i as int)) == path.steps@.subrange(from as int, i as int),
            decreases path.steps@.len() - i,
        ))]
        while i < path.steps.len() {
            proof! {
                assert(path.steps@.take(i + 1).drop_last() =~= path.steps@.take(i as int));
                assert(path.steps@.take(i + 1).last() == path.steps@[i as int]);
                if !is_a_list(path.steps@[i as int]) {
                    assert(since_list(path.steps@.take(i + 1)) =~= path.steps@.subrange(from as int, i + 1));
                }
            }
            if matches!(path.steps[i], Step::Field { repeated: true, .. }) {
                let part = slice_subrange(path.steps.as_slice(), from, i + 1);
                proof_decl! { let ghost had = parts@; }
                parts.push(part);
                proof! {
                    assert(is_a_list(path.steps@[i as int]));
                    assert(part@ =~= since_list(path.steps@.take(i as int)).push(path.steps@[i as int]));
                    assert forall|n: int| 0 <= n < parts@.len() implies (#[trigger] parts@[n])@ == level_parts(path.steps@.take(i + 1))[n] by {
                        if n < had.len() {
                            assert(parts@[n] == had[n]);
                        }
                    }
                    assert(since_list(path.steps@.take(i + 1)) =~= path.steps@.subrange(i + 1, i + 1));
                }
                from = i + 1;
            }
            i += 1;
        }
        proof! {
            assert(path.steps@.take(i as int) =~= path.steps@);
            lemma_level_parts(path.steps@);
        }
        let rest = slice_subrange(path.steps.as_slice(), from, path.steps.len());
        match parts.first() {
            Some(first) => self.ask_graph(first),
            None => {
                self.ask_graph(&path.steps);
                if path.timed {
                    let above = if path.steps.is_empty() {
                        path.steps.as_slice()
                    } else {
                        slice_subrange(path.steps.as_slice(), 0, path.steps.len() - 1)
                    };
                    self.ask_graph(above);
                }
            }
        }
        let mut levels: Vec<(Term, String)> = Vec::new();
        let mut column: Option<String> = None;
        let mut n = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                n <= parts@.len(),
                parts@.len() <= path.steps@.len(),
                parts@.len() == level_parts(path.steps@).len(),
                forall|m: int| 0 <= m < parts@.len() ==> (#[trigger] parts@[m])@ == level_parts(path.steps@)[m],
                levels@.len() == n,
                input_grows(*old(self), *self),
                n == 0 ==> self.depths == old(self).depths && self.source == old(self).source,
                column is Some <==> n > 0,
                n > 0 ==> column->0@ == written_as(all_said(level_parts(path.steps@)[0])) && self.sets(column->0@),
                forall|m: int| 0 <= m < n ==> (#[trigger] levels@[m]).1@ == element_name(m),
                forall|m: int| 0 < m < n && all_fields(level_parts(path.steps@)[m]) ==> forall|w: World, s: Scope, v: Value|
                    s.elements.contains_pair(element_name(m - 1), v) ==> #[trigger] worth(
                        w,
                        (#[trigger] levels@[m]).0,
                        s,
                        or_none(under_keys(v, names_typed(level_parts(path.steps@)[m]))),
                    ),
            decreases parts@.len() - n,
        ))]
        while n < parts.len() {
            let part: &[Step] = parts[n];
            proof_decl! { let ghost had = levels@; }
            let list = if n == 0 {
                let shown = written(part);
                let value = or_empty(value_of(None, part, at), at);
                self.zeros.push((shown.clone(), empty_list()));
                proof_decl! { let ghost zeroed = *self; }
                self.set(0, &shown, value);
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
                let list = Term::field(&shown, None).at(at, &[]);
                column = Some(shown);
                list
            } else {
                let above = element_of_level(n);
                let read = Term::element(&above);
                proof_decl! { let ghost bare = read; }
                let read = read.at(at, &[]);
                proof! {
                    assert forall|w: World, s: Scope, v: Value| s.elements.contains_pair(element_name(n - 1), v)
                        implies #[trigger] worth(w, read, s, v) by {
                        lemma_plain_gives(w, means::Term::Element(above@), s, v);
                        assert(worth(w, bare, s, v));
                        lemma_placed_worth(w, read, bare, s, v);
                    }
                }
                proof_decl! { let ghost element = read; }
                let value = steps_into(read, part, false, at);
                proof_decl! { let ghost read_below = value; }
                let list = or_empty(value, at);
                proof! {
                    if all_fields(part@) {
                        assert forall|w: World, s: Scope, v: Value| s.elements.contains_pair(element_name(n - 1), v)
                            implies #[trigger] worth(w, list, s, or_none(under_keys(v, names_typed(part@)))) by {
                            assert(worth(w, element, s, v));
                            assert(worth(w, read_below, s, under_keys(v, names_typed(part@))));
                        }
                    }
                }
                list
            };
            let name = element_of_level(n + 1);
            levels.push((list, name));
            proof! {
                assert forall|m: int| 0 <= m < n + 1 implies (#[trigger] levels@[m]).1@ == element_name(m) by {
                    if m < n {
                        assert(levels@[m] == had[m]);
                    }
                }
                assert forall|m: int| 0 < m < n + 1 && all_fields(level_parts(path.steps@)[m]) implies forall|w: World, s: Scope, v: Value|
                    s.elements.contains_pair(element_name(m - 1), v) ==> #[trigger] worth(
                        w,
                        (#[trigger] levels@[m]).0,
                        s,
                        or_none(under_keys(v, names_typed(level_parts(path.steps@)[m]))),
                    ) by {
                    if m < n {
                        assert(levels@[m] == had[m]);
                    }
                }
            }
            n += 1;
        }
        let last = if levels.is_empty() {
            None
        } else {
            Some(element_of_level(levels.len()))
        };
        let made = match &last {
            Some(name) => Term::element(name),
            None => Term::field(&written(&path.steps), None),
        };
        proof_decl! { let ghost bare = made; }
        let mut leaf = made.at(at, &[]);
        proof! {
            if levels@.len() > 0 {
                let name = element_name(levels@.len() - 1);
                assert forall|w: World, s: Scope, v: Value| s.elements.contains_pair(name, v)
                    implies #[trigger] worth(w, leaf, s, v) by {
                    lemma_plain_gives(w, means::Term::Element(name), s, v);
                    assert(worth(w, bare, s, v));
                    lemma_placed_worth(w, leaf, bare, s, v);
                }
            }
        }
        if !rest.is_empty() {
            leaf = steps_into(leaf, rest, path.timed, at);
            if let Some(zero) = path.zero.term(profile) {
                leaf = call("coalesce", vec![leaf, zero]).at(at, &[]);
            }
        }
        proof! {
            assert(rest@ == since_list(path.steps@));
        }
        Quantified {
            levels,
            leaf,
            zero: path.zero.clone(),
            column,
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
            chained(
                self.depths@,
                r.formal(),
                from.formal(),
                self.depths@.len() as int,
                last_of(self.depths@, self.depths@.len() as int),
            ),
    )]
    pub(super) fn plan(&self, from: Plan, at: ByteSpan) -> Plan {
        let mut plan = from;
        let mut depth = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                depth <= self.depths@.len(),
                self.unnests_nothing() && depth == 0 ==> plan.formal() == from.formal(),
                self.unnests_nothing() && depth > 0 ==> sets_over(plan.formal(), from.formal(), self.depths@[0].0@),
                chained(self.depths@, plan.formal(), from.formal(), depth as int, last_of(self.depths@, depth as int)),
            decreases self.depths@.len() - depth,
        ))]
        while depth < self.depths.len() {
            let (set, lists) = &self.depths[depth];
            proof_decl! { let ghost before = plan.formal(); }
            if !set.is_empty() {
                plan = plan.map(copied(set)).at(at, &[]);
            }
            proof! {
                assert(sets_over(plan.formal(), before, self.depths@[depth as int].0@));
                lemma_chain_set(self.depths@, plan.formal(), before, from.formal(), depth as int);
            }
            let mut i = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    i <= lists@.len(),
                    lists@ == self.depths@[depth as int].1@,
                    depth < self.depths@.len(),
                    self.unnests_nothing() ==> sets_over(plan.formal(), from.formal(), self.depths@[0].0@),
                    chained(self.depths@, plan.formal(), from.formal(), depth + 1, i as int),
                decreases lists@.len() - i,
            ))]
            while i < lists.len() {
                let (list, element) = &lists[i];
                proof_decl! { let ghost before = plan.formal(); }
                let columns = vec![(list.clone(), element.clone())];
                proof! {
                    assert(each_two(columns@)->List_0 =~= each_two(seq![lists@[i as int]])->List_0);
                }
                plan = plan
                    .expand(columns, DropKeep::Keep, DropKeep::Keep, Maps::One)
                    .at(at, &[]);
                proof! {
                    let pair = lists@[i as int];
                    assert(spreads(plan.formal(), before, pair));
                    lemma_chain_spread(self.depths@, plan.formal(), before, from.formal(), depth as int, i as int);
                }
                i += 1;
            }
            depth += 1;
        }
        plan
    }

    /// The columns this input made, which a join has to carry.
    #[verus_verify]
    #[verus_spec(r =>
        ensures
            forall|name: Seq<char>| #[trigger]
                self.sets(name) <==> exists|k: int| 0 <= k < r@.len() && (#[trigger] r@[k])@ == name,
    )]
    pub(super) fn columns(&self) -> Vec<String> {
        let mut out: Vec<String> = Vec::new();
        let mut d = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                d <= self.depths@.len(),
                forall|a: int, b: int|
                    0 <= a < d && 0 <= b < self.depths@[a].0@.len() ==> has_text(
                        out@,
                        (#[trigger] self.depths@[a].0@[b]).0@,
                    ),
                forall|k: int| 0 <= k < out@.len() ==> self.sets((#[trigger] out@[k])@),
            decreases self.depths@.len() - d,
        ))]
        while d < self.depths.len() {
            let set = &self.depths[d].0;
            let mut c = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    d < self.depths@.len(),
                    *set == self.depths@[d as int].0,
                    c <= set@.len(),
                    forall|a: int, b: int|
                        0 <= a < d && 0 <= b < self.depths@[a].0@.len() ==> has_text(
                            out@,
                            (#[trigger] self.depths@[a].0@[b]).0@,
                        ),
                    forall|b: int| 0 <= b < c ==> has_text(out@, (#[trigger] set@[b]).0@),
                    forall|k: int| 0 <= k < out@.len() ==> self.sets((#[trigger] out@[k])@),
                decreases set@.len() - c,
            ))]
            while c < set.len() {
                let name = &set[c].0;
                let mut i = 0;
                #[cfg_attr(verus_keep_ghost, verus_spec(
                    invariant
                        i <= out@.len(),
                        forall|k: int| 0 <= k < i ==> (#[trigger] out@[k])@ != name@,
                    invariant_except_break
                        true,
                    ensures
                        i <= out@.len(),
                        i < out@.len() ==> out@[i as int]@ == name@,
                        i == out@.len() ==> forall|k: int| 0 <= k < out@.len() ==> (#[trigger] out@[k])@ != name@,
                    decreases out@.len() - i,
                ))]
                while i < out.len() {
                    if out[i].as_str() == name.as_str() {
                        break;
                    }
                    i += 1;
                }
                proof! {
                    if i < out@.len() {
                        assert(out@[i as int]@ == set@[c as int].0@);
                    }
                }
                if i == out.len() {
                    proof_decl! { let ghost before = out@; }
                    out.push(name.clone());
                    proof! {
                        assert(out@[before.len() as int]@ == set@[c as int].0@);
                        assert(self.depths@[d as int].0@[c as int].0@ == name@);
                        assert forall|text: Seq<char>| #[trigger] has_text(before, text) implies has_text(out@, text) by {
                            let k = choose|k: int| 0 <= k < before.len() && (#[trigger] before[k])@ == text;
                            assert(out@[k] == before[k]);
                        }
                    }
                }
                c += 1;
            }
            d += 1;
        }
        proof! {
            assert forall|name: Seq<char>| #[trigger] self.sets(name) implies has_text(out@, name) by {
                let (a, b) = choose|a: int, b: int|
                    0 <= a < self.depths@.len() && 0 <= b < self.depths@[a].0@.len()
                        && (#[trigger] self.depths@[a].0@[b]).0@ == name;
                assert(has_text(out@, self.depths@[a].0@[b].0@));
            }
            assert forall|name: Seq<char>| has_text(out@, name) implies #[trigger] self.sets(name) by {
                let k = choose|k: int| 0 <= k < out@.len() && (#[trigger] out@[k])@ == name;
                assert(self.sets(out@[k]@));
            }
        }
        out
    }

    /// Whether any repeated field is unnested, so that one event may give
    /// several rows.
    #[verus_spec(r =>
        ensures
            r == self.unnests_some(),
    )]
    pub(super) fn unnests(&self) -> bool {
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= self.depths@.len(),
                forall|d: int| 0 <= d < i ==> (#[trigger] self.depths@[d]).1@.len() == 0,
            decreases self.depths@.len() - i,
        ))]
        while i < self.depths.len() {
            if !self.depths[i].1.is_empty() {
                return true;
            }
            i += 1;
        }
        false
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
