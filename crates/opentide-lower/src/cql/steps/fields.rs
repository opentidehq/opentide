//! Setting several fields of each row, each from what the row held before.
use opentide_core::ByteSpan;
use opentide_cql::reading::{Arg, Call};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value};
use vstd::prelude::*;

use crate::form::{Choice, Op, Term};

use super::super::DEPTH;
#[cfg(verus_keep_ghost)]
use super::super::expr::vendors_worth;
#[cfg(verus_keep_ghost)]
use super::super::flow::bridge::lemma_worth_there;
#[cfg(verus_keep_ghost)]
use super::super::flow::chain::lemma_behind_closed;
#[cfg(verus_keep_ghost)]
use super::super::flow::columns::can_set;
#[cfg(verus_keep_ghost)]
use super::super::flow::fields::{fields_of, may_put, nth, put_says};
#[cfg(verus_keep_ghost)]
use super::super::flow::fields_set::*;
#[cfg(verus_keep_ghost)]
use super::super::flow::flags::flag_says;
#[cfg(verus_keep_ghost)]
use super::super::flow::layouts::sets_in;
#[cfg(verus_keep_ghost)]
use super::super::flow::puts::sets_as;
#[cfg(verus_keep_ghost)]
use super::super::flow::widths::part_says;
#[cfg(verus_keep_ghost)]
use super::super::flow::{self, each_by, holds_field, worth_there};
#[cfg(verus_keep_ghost)]
use super::super::lemma_plans_vendors;
#[cfg(verus_keep_ghost)]
use super::super::meaning::{Asked, args_of, argument, items_of};
use super::super::names::bare;
#[cfg(verus_keep_ghost)]
use super::super::names::texts_of;
#[cfg(verus_keep_ghost)]
use super::super::numbers::held::{lemma_flag_holds, lemma_flag_row};
#[cfg(verus_keep_ghost)]
use super::super::stages::read::columns::spelled;
#[cfg(verus_keep_ghost)]
use super::super::stages::read::fields::*;
#[cfg(verus_keep_ghost)]
use super::super::stages::rows::whole;
use super::super::{Columns, Flow, Lowerer};
use super::Field;
#[cfg(verus_keep_ghost)]
use super::chain::staged;
use super::written::{given, items_in, text_written};
use crate::placed::term;
#[cfg(verus_keep_ghost)]
use crate::told::{lemma_text_worth, worth};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::get;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;

verus! {

/// What a module has for a flag of a value whose bits it does not read: what the box of
/// the call answers under the flag's name.
pub(in crate::cql) open spec fn flag_open(call: Call, key: Text, depth: nat) -> spec_fn(
    Asked,
) -> Value {
    |q: Asked| get(vendors_worth(call, depth)(q), Value::Str(key))
}

/// Flags, as the meaning has them.
pub(in crate::cql) open spec fn as_flags(of: Seq<(u32, String)>) -> Seq<(nat, Text)> {
    of.map_values(|one: (u32, String)| (one.0 as nat, one.1@))
}

/// Widths, as the meaning has them.
pub(in crate::cql) open spec fn as_widths(of: Seq<i64>) -> Seq<int> {
    of.map_values(|one: i64| one as int)
}

/// What each of several fields is given.
#[cfg(verus_keep_ghost)]
pub(in crate::cql) type EachSays = spec_fn(int) -> flow::Says;

} // verus!
/// Whether each of some names can be set as a field, and there is one.
#[verus_spec(r =>
    ensures
        r ==> names@.len() > 0 && forall|i: int|
            0 <= i < names@.len() ==> can_set(cols.layout(), (#[trigger] names@[i])@),
)]
pub(in crate::cql) fn all_free(cols: &Columns, names: &[String]) -> bool {
    let mut next = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            next <= names@.len(),
            forall|i: int| 0 <= i < next ==> can_set(cols.layout(), (#[trigger] names@[i])@),
        decreases names@.len() - next,
    ))]
    while next < names.len() {
        let name = &names[next];
        if name.is_empty() || cols.within(name) {
            return false;
        }
        next += 1;
    }
    !names.is_empty()
}

/// Whether each name is one that a stage here writes, none twice: no `@` name,
/// which is the event's own.
#[verus_spec(r =>
    ensures
        r ==> texts_of(names@).no_duplicates(),
)]
#[expect(
    clippy::chars_next_cmp,
    reason = "Verus knows chars().next() and not starts_with()"
)]
pub(in crate::cql) fn own_names_all(names: &[String]) -> bool {
    let mut next = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            next <= names@.len(),
            forall|i: int, j: int| 0 <= i < j < next ==> (#[trigger] names@[i])@ != (#[trigger] names@[j])@,
        decreases names@.len() - next,
    ))]
    while next < names.len() {
        let name = names[next].as_str();
        if name.chars().next() == Some('@') {
            return false;
        }
        let mut before = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                before <= next < names@.len(),
                name@ == names@[next as int]@,
                forall|i: int| 0 <= i < before ==> (#[trigger] names@[i])@ != name@,
            decreases next - before,
        ))]
        while before < next {
            if names[before].as_str() == name {
                return false;
            }
            before += 1;
        }
        next += 1;
    }
    proof! {
        let texts = texts_of(names@);
        assert forall|i: int, j: int| 0 <= i < texts.len() && 0 <= j < texts.len() && i != j implies texts[i]
            != texts[j] by {
            if i < j {
                assert(names@[i]@ != names@[j]@);
            } else {
                assert(names@[j]@ != names@[i]@);
            }
        }
    }
    true
}

/// A number as `str::parse` reads it.
#[verus_verify(external_body)]
#[verus_spec(r =>
    ensures
        r matches Some(n) ==> whole(text@) == Some(n as int),
)]
pub(in crate::cql) fn bit_number(text: &str) -> Option<u32> {
    text.parse().ok()
}

/// A width as `str::parse` reads it, above 0.
#[verus_verify(external_body)]
#[verus_spec(r =>
    ensures
        r matches Some(n) ==> whole(text@) == Some(n as int) && 0 < n,
)]
fn width_number(text: &str) -> Option<i64> {
    text.parse().ok().filter(|width| *width > 0)
}

/// The widths that a call writes.
#[verus_spec(r =>
    ensures
        r matches Some(widths) ==> widths_of(args_of(*call)) == Some(as_widths(widths@))
            && forall|i: int| 0 <= i < widths@.len() ==> (#[trigger] widths@[i]) > 0,
)]
pub(in crate::cql) fn widths_given(call: &Call) -> Option<Vec<i64>> {
    let arg = given(call, "widths")?;
    let items: Vec<&Arg> = match items_in(arg) {
        Some(items) => {
            let mut all: Vec<&Arg> = Vec::with_capacity(items.len());
            let mut next = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    next <= items@.len(),
                    all@.len() == next,
                    forall|i: int| 0 <= i < next ==> *(#[trigger] all@[i]) == items@[i],
                decreases items@.len() - next,
            ))]
            while next < items.len() {
                all.push(&items[next]);
                next += 1;
            }
            all
        }
        None => vec![arg],
    };
    proof! { assert(items_of(*arg) =~= items@.map_values(|one: &Arg| *one)); }
    let mut widths: Vec<i64> = Vec::with_capacity(items.len());
    let mut next = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            next <= items@.len(),
            widths@.len() == next,
            items_of(*arg) =~= items@.map_values(|one: &Arg| *one),
            forall|i: int| 0 <= i < next ==> (#[trigger] widths@[i]) > 0 && (spelled(*items@[i])
                matches Some(t) && whole(t) == Some(widths@[i] as int)),
        decreases items@.len() - next,
    ))]
    while next < items.len() {
        let text = text_written(items[next])?;
        let width = width_number(text.as_str())?;
        widths.push(width);
        next += 1;
    }
    proof! {
        let of = items_of(*arg);
        assert forall|i: int| 0 <= i < of.len() implies (spelled(#[trigger] of[i]) matches Some(t)
            && (whole(t) matches Some(n) && 0 < n)) by {
            assert(of[i] == *items@[i]);
            assert(widths@[i] > 0);
        }
        assert(as_widths(widths@) =~= Seq::new(of.len(), |i: int| whole(spelled(of[i])->0)->0)) by {
            assert forall|i: int| 0 <= i < of.len() implies #[trigger] as_widths(widths@)[i]
                == whole(spelled(of[i])->0)->0 by {
                assert(of[i] == *items@[i]);
                assert(widths@[i] > 0);
            }
        }
    }
    Some(widths)
}

/// A flag as it is written, `[bit, name]`, of a bit from 0 to 63.
#[verus_spec(r =>
    ensures
        r matches Some(flag) ==> flag_written(*item) == Some((flag.0 as nat, flag.1@)),
)]
fn flag_item(item: &Arg) -> Option<(u32, String)> {
    let pair = items_in(item)?;
    if pair.len() != 2 {
        return None;
    }
    let number = text_written(&pair[0])?;
    let bit = bit_number(number.as_str())?;
    let name = text_written(&pair[1])?;
    let name = bare(name.as_str());
    if bit > 63 || name.is_empty() {
        return None;
    }
    Some((bit, name))
}

/// The flags of a parameter as they are written, no two of one bit or one name.
#[verus_spec(r =>
    ensures
        r matches Some(flags) ==> flags_of(args_of(*call), parameter@) == Some(as_flags(flags@))
            && named_apart(as_flags(flags@))
            && forall|i: int| 0 <= i < flags@.len() ==> (#[trigger] flags@[i]).1@.len() > 0 && flags@[i].0 < 64,
)]
pub(in crate::cql) fn flags_given(call: &Call, parameter: &str) -> Option<Vec<(u32, String)>> {
    let arg = given(call, parameter)?;
    let items = items_in(arg)?;
    let mut flags: Vec<(u32, String)> = Vec::new();
    let mut next = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            next <= items@.len(),
            flags@.len() == next,
            items_of(*arg) == items@,
            forall|i: int| 0 <= i < next ==> flag_written(#[trigger] items@[i])
                == Some((flags@[i].0 as nat, flags@[i].1@)),
            forall|i: int| 0 <= i < next ==> (#[trigger] flags@[i]).1@.len() > 0 && flags@[i].0 < 64,
            forall|i: int, j: int| #![trigger flags@[i], flags@[j]]
                0 <= i < next && 0 <= j < next && flags@[i].1@ == flags@[j].1@ ==> i == j,
        decreases items@.len() - next,
    ))]
    while next < items.len() {
        let (bit, name) = flag_item(&items[next])?;
        let mut before = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                before <= next == flags@.len(),
                forall|i: int| 0 <= i < before ==> (#[trigger] flags@[i]).1@ != name@,
            decreases next - before,
        ))]
        while before < next {
            if flags[before].0 == bit || flags[before].1.as_str() == name.as_str() {
                return None;
            }
            before += 1;
        }
        flags.push((bit, name));
        next += 1;
    }
    if flags.is_empty() {
        return None;
    }
    proof! {
        let all = as_flags(flags@);
        assert(all =~= Seq::new(items@.len(), |i: int| flag_written(items@[i])->0));
        assert forall|i: int| 0 <= i < items@.len() implies flag_written(#[trigger] items@[i]) is Some by {}
        assert(named_apart(all)) by {
            assert forall|i: int, j: int|
                #![trigger all[i], all[j]]
                0 <= i < all.len() && 0 <= j < all.len() && all[i].1 == all[j].1 implies i == j by {
                assert(flags@[i].1@ == flags@[j].1@);
            }
        }
    }
    Some(flags)
}

/// Flags in the order of their bits, which the module sets them in.
#[verus_spec(r =>
    requires
        forall|i: int| 0 <= i < flags@.len() ==> (#[trigger] flags@[i]).0 < 64,
    ensures
        forall|k: int| 0 <= k < r@.len() ==> as_flags(flags@).contains(#[trigger] as_flags(r@)[k]),
        forall|i: int| 0 <= i < flags@.len() ==> as_flags(r@).contains(#[trigger] as_flags(flags@)[i]),
)]
pub(in crate::cql) fn by_bit(flags: &[(u32, String)]) -> Vec<(u32, String)> {
    let mut sorted: Vec<(u32, String)> = Vec::new();
    let mut bit = 0_u32;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            bit <= 64,
            forall|k: int| 0 <= k < sorted@.len() ==> as_flags(flags@).contains(#[trigger] as_flags(sorted@)[k]),
            forall|i: int| 0 <= i < flags@.len() && flags@[i].0 < bit
                ==> as_flags(sorted@).contains(#[trigger] as_flags(flags@)[i]),
        decreases 64 - bit,
    ))]
    while bit < 64 {
        let mut next = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                next <= flags@.len(),
                forall|k: int| 0 <= k < sorted@.len() ==> as_flags(flags@).contains(#[trigger] as_flags(sorted@)[k]),
                forall|i: int| 0 <= i < flags@.len() && (flags@[i].0 < bit || (flags@[i].0 == bit && i < next))
                    ==> as_flags(sorted@).contains(#[trigger] as_flags(flags@)[i]),
            decreases flags@.len() - next,
        ))]
        while next < flags.len() {
            if flags[next].0 == bit {
                let one = (flags[next].0, flags[next].1.clone());
                proof_decl! { let ghost was = sorted@; }
                sorted.push(one);
                proof! {
                    let now = as_flags(sorted@);
                    assert(now =~= as_flags(was).push(as_flags(flags@)[next as int]));
                    assert forall|i: int| 0 <= i < flags@.len() && (flags@[i].0 < bit || (flags@[i].0 == bit && i < next + 1))
                        implies now.contains(#[trigger] as_flags(flags@)[i]) by {
                        if i == next {
                            assert(now[was.len() as int] == as_flags(flags@)[i]);
                        } else {
                            let k = as_flags(was).index_of(as_flags(flags@)[i]);
                            assert(now[k] == as_flags(flags@)[i]);
                        }
                    }
                    assert forall|k: int| 0 <= k < sorted@.len() implies as_flags(flags@).contains(#[trigger] now[k]) by {
                        if k < was.len() {
                            assert(now[k] == as_flags(was)[k]);
                        } else {
                            assert(as_flags(flags@)[next as int] == now[k]);
                        }
                    }
                }
            }
            next += 1;
        }
        bit += 1;
    }
    sorted
}

#[verus_verify]
impl Lowerer<'_> {
    /// The value of a flag's field: `"true"` or `"false"` by the bit of the number
    /// in `number`, nothing for a missing field and, with `onlyTrue`, for a bit that
    /// is not set, and what the box of the call answers under the flag's name for a value
    /// that is no whole number of 64 bits (`held_number`).
    #[verus_spec(r =>
        requires
            crate::cql::steps::pending_holds(),
            argument(args_of(*call), "field"@) matches Some(arg) && spelled(arg) == Some(number@),
        ensures
            final(self).query == old(self).query,
            final(self).depth == old(self).depth,
            final(self).plans() == old(self).plans(),
            r matches Some(term) ==> {
                let says = flag_says(number@, bit as nat, only_true, flag_open(*call, key@, old(self).depth as nat));
                &&& worth_there(old(self).plans(), old(self).query@, cols.layout(), term, says)
                &&& holds_field(old(self).plans(), old(self).query@, cols.layout(), says, false)
            },
    )]
    pub(in crate::cql) fn flag_value(
        &mut self,
        call: &Call,
        cols: &Columns,
        number: &str,
        (bit, key, only_true): (u32, &str, bool),
    ) -> Option<Term> {
        if bit > 63 || self.depth >= DEPTH {
            return None;
        }
        let at = call.at;
        let read = self.read(number, cols, at).0;
        let answered = self.boxed_worth(call, cols);
        proof_decl! { let ghost boxed = answered; }
        let name = term(&self.s, Term::text(key), at);
        proof_decl! { let ghost named_ = name; }
        let under = self.two("get", answered, name, at);
        proof_decl! { let ghost found = under; }
        let tested = read.again();
        let numbered = read.again();
        proof_decl! { let ghost (tested_, numbered_) = (tested, numbered); }
        let other = self.where_there(tested, under, at);
        proof_decl! { let ghost others = other; }
        let r = self.by_its_bit(numbered, bit, only_true, other, at);
        proof! {
            let place = old(self).place(*cols);
            let depth = old(self).depth as nat;
            assert forall|w: World, s: Scope| #[trigger] worth(w, named_, s, Value::Str(key@)) by {
                lemma_text_worth(w, named_, s, key@);
            }
            lemma_flag_row(place, r, tested_, numbered_, boxed, named_, found, others, number@, bit as nat, only_true, *call, key@, depth);
            let says = flag_says(number@, bit as nat, only_true, flag_open(*call, key@, depth));
            lemma_plans_vendors(*old(self));
            lemma_worth_there(old(self).plans(), old(self).query@, cols.layout(), r, says);
            lemma_flag_holds(old(self).plans(), old(self).query@, cols.layout(), number@, bit as nat, only_true, *call, key@, depth);
        }
        Some(r)
    }

    /// The value of a column of `parseFixedWidth()`: `width` characters of the text of
    /// a field from `start` on, trimmed if asked, and nothing where the text ends
    /// before them.
    ///
    /// Stated and not proved: that comes with CQL's values.
    // unproved(pending #5245): stated under `pending_holds`
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        requires
            crate::cql::steps::pending_holds(),
        ensures
            worth_there(self.plans(), self.query@, cols.layout(), r, part_says(number@, start as int, width as int, trim)),
            holds_field(self.plans(), self.query@, cols.layout(), part_says(number@, start as int, width as int, trim), false),
    )]
    pub(in crate::cql) fn fixed_part(
        &self,
        number: &str,
        cols: &Columns,
        (start, width, trim): (i64, i64, bool),
        at: ByteSpan,
    ) -> Term {
        let unit =
            |of: &Self| Choice::open(&of.profile.unknown("fixed_width_unit"), "char", "utf16");
        let text = |of: &Self| of.read(number, cols, at).0;
        let length = Term::call("length", vec![text(self)]).with("unit", unit(self));
        let length = self.at(length, at);
        let reaches = self.holds(length, Op::Gt, self.whole(start, at), at);
        let numbers = vec![text(self), self.whole(start, at), self.whole(width, at)];
        let part = Term::call("substring", numbers).with("unit", unit(self));
        let mut part = self.at(part, at);
        if trim {
            part = self.at(Term::call("trim", vec![part]).with("side", "both"), at);
        }
        self.at(Term::choose(vec![(reaches, part)], None), at)
    }

    /// Sets several fields, each from what the row held before: `says` is what each
    /// one gets, and `does` what the stage may make of an event.
    #[verus_spec(
        with
            Ghost(says): Ghost<EachSays>,
            Ghost(does): Ghost<flow::Does>,
        requires
            old(flow).told(self.query@, self.plans()),
            staged(*old(flow)),
            forall|k: int| 0 <= k < fields@.len() ==> {
                &&& can_set(old(flow).cols.layout(), (#[trigger] fields@[k]).name@)
                &&& worth_there(self.plans(), self.query@, old(flow).cols.layout(), fields@[k].value, says(k))
                &&& holds_field(self.plans(), self.query@, old(flow).cols.layout(), says(k), fields@[k].number)
            },
            sets_as(self.plans(), old(flow).shape(self.query@), fields_of(fields@), each_of(says, fields@.len()), does),
        ensures
            final(flow).told(self.query@, self.plans()),
            staged(*final(flow)),
            final(flow).may() == flow::behind(old(flow).may(), each_by(does)),
            final(flow).cols.layout() == sets_in(old(flow).cols.layout(), fields_of(fields@)),
            final(flow).cols.kept().1 == old(flow).cols.kept().1,
            final(flow).cols.kept().2 == old(flow).cols.kept().2,
    )]
    pub(in crate::cql) fn put_each(&self, flow: &mut Flow, at: ByteSpan, fields: Vec<Field>) {
        proof_decl! {
            let ghost was = *flow;
            let ghost all = fields@;
            let ghost values = each_of(says, all.len());
        }
        let own = Vec::new();
        proof! {
            let (query, names) = (self.query@, self.plans());
            let s = was.shape(query);
            assert(own@ =~= Seq::empty());
            assert(fields_of(all).len() == all.len());
            assert forall|k: int| 0 <= k < all.len() implies #[trigger] nth(values, k) =~= says(k) by {
                assert forall|q: super::super::meaning::Asked| #[trigger] nth(values, k)(q) == says(k)(q) by {}
            }
            assert(may_put(s, was.cols.kept(), all, own@)) by {
                assert forall|i: int| 0 <= i < all.len() implies can_set(s.cols, (#[trigger] all[i]).name@) by {}
            }
            assert(put_says(names, s, all, own@, values, does)) by {
                assert forall|q: super::super::meaning::Asked| (#[trigger] values(q)).len() == all.len() + own@.len() by {}
                assert forall|k: int| 0 <= k < all.len() implies worth_there(names, s.query, s.cols, (#[trigger] all[k]).value, nth(values, k)) by {
                    assert(nth(values, k) =~= says(k));
                }
                assert forall|k: int| 0 <= k < all.len() implies holds_field(names, s.query, s.cols, nth(values, k), (#[trigger] all[k]).number) by {
                    assert(nth(values, k) =~= says(k));
                }
            }
        }
        proof_with! { Ghost(values), Ghost(does) }
        self.put(flow, at, fields, own);
        proof! {
            lemma_sets_in_keeps(was.cols.layout(), fields_of(all));
            lemma_behind_closed(was.may(), each_by(does));
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{bit_number, width_number};

    #[test]
    fn a_width_is_the_number_above_0_that_its_text_writes() {
        assert_eq!(width_number("1"), Some(1));
        assert_eq!(width_number("+12"), Some(12));
        for none in ["", "0", "-1", " 1", "1.0", "a", "9223372036854775808"] {
            assert_eq!(width_number(none), None);
        }
    }

    #[test]
    fn a_bit_is_the_number_its_text_writes() {
        assert_eq!(bit_number("0"), Some(0));
        assert_eq!(bit_number("+63"), Some(63));
        assert_eq!(bit_number("007"), Some(7));
        for none in ["", "-1", "-0", " 1", "1.0", "a", "99999999999"] {
            assert_eq!(bit_number(none), None);
        }
    }
}
