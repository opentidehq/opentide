//! What comes after the rows of a query: `dedup`, `order`, `limit`, `select`,
//! `export` and the options.
//!
//! Each step is the node that `steps` says, and `limit`, `dedup` and the columns of groups are
//! built as `page` and `shows` ask.
//!
//! Verus: proved in #5246
use opentide_core::ByteSpan;
use opentide_mir::spelled::characters;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Text;
#[cfg(verus_keep_ghost)]
use opentide_semantics::{text::ascii_lower, text::fold, words::Case};
#[cfg(verus_keep_ghost)]
use opentide_yaral::reading::Setting;
use opentide_yaral::reading::{Kind, Line, Listed, Part, Query, Says};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use opentide_semantics::{env::Scope, meaning::World, value::Value};

#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;

#[cfg(verus_keep_ghost)]
use super::boxes::lemma_grows_on;
#[cfg(verus_keep_ghost)]
use super::carried::above;
use super::carried::under;
#[cfg(verus_keep_ghost)]
use super::catalogue::meant;
use super::clauses::written_of;
#[cfg(verus_keep_ghost)]
use super::columns::{lemma_placed, reads};
use super::compare::one_of_reference;
use super::exists::ROW;
#[cfg(verus_keep_ghost)]
use super::expr::lemma_placed_worth;
#[cfg(verus_keep_ghost)]
use super::expr::{covered, gives_value};
#[cfg(verus_keep_ghost)]
use super::fields::placeless;
use super::fields::{self, Raw, Source, Step};
#[cfg(verus_keep_ghost)]
use super::fits::{carried_name, grows, proved_in};
#[cfg(verus_keep_ghost)]
use super::fits::{located, read_term};
#[cfg(verus_keep_ghost)]
use super::gathering::repeats_in;
#[cfg(verus_keep_ghost)]
use super::meaning::stages::after::{is_kept_field, listed_of, sorts};
use super::named::Names;
#[cfg(verus_keep_ghost)]
use super::page::{
    dedup_step, first_or_last, is_missing_place, is_the_order, lemma_grows_aside, lemma_limits_on,
    lemma_no_terms, lemma_one_key_more, lemma_one_more, lemma_sorts_to, lemma_worth_on,
    limits_steps, list_covered, no_repeated_key, order_covered, order_terms, repeated_key,
    sorted_parts, sorts_to, terms_worth,
};
#[cfg(verus_keep_ghost)]
use super::shows::{
    distinct_columns, has_column_of, left_listed, lemma_set_from, lemma_set_more, names_column,
    names_known, one_list, set_listed, shows_step, terms_of,
};
#[cfg(verus_keep_ghost)]
use super::spelled::{all_said, said};
#[cfg(verus_keep_ghost)]
#[cfg(verus_keep_ghost)]
use super::spelled::{walked, written_as, written_of_path};
#[cfg(verus_keep_ghost)]
use super::steps::{
    back_set, beside_set, is_over, is_step, is_written_beside, keep_members, listed_names,
    map_members, names_of, put_aside, set_members, texts_of, write_members,
};
use super::{Ctx, Lowering};
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Argument, Boxed, Choice, Constant, Keys, Limit, Order, Plan, Term, Why};
#[cfg(verus_keep_ghost)]
use crate::made::each;
#[cfg(verus_keep_ghost)]
use crate::made::nodes::is_node;
use crate::session::Session;
#[cfg(verus_keep_ghost)]
use crate::told::{lemma_constant_worth, worth};
use crate::words::{BoxRows, Dir, MissingKey, Place};

/// A step after the rows of a query, with what it reads.
#[verus_verify]
pub(super) enum After {
    /// The first rows of each group, in an order.
    Keep(u32, Keys<Term>, Order),
    /// These columns alone.
    Select(Vec<(String, Term)>),
    /// All columns but these.
    Unselect(Vec<String>),
    /// The rows sent to a table, which gets these columns beside theirs. The
    /// rows after it do not have them. The last are the columns of that name
    /// that a join with the table made, which they still have.
    Write(String, Vec<(String, Term)>, Vec<String>),
    /// A statement of `export` that is no write.
    Export(Boxed),
    /// An option that no page has.
    Option(Boxed),
    /// The option that holds back detections.
    Suppression(Boxed),
}

#[verus_verify]
impl After {
    /// The rows of `plan` after this step.
    #[verus_spec(r =>
        ensures
            is_over(r.formal(), self, plan.formal()),
    )]
    pub(super) fn over(self, plan: Plan, at: ByteSpan) -> Plan {
        match self {
            Self::Keep(n, per, order) => {
                proof_decl! { let ghost members = keep_members(plan.formal(), n, per, order); }
                let node = plan.keep(Limit::stated(n), per, order);
                proof! { assert(is_node(node.formal(), "keep"@, members)); }
                node.at(at, &[])
            }
            Self::Select(set) => {
                proof_decl! { let ghost (from, all) = (plan.formal(), set@); }
                let names = names_in(&set);
                proof! { assert(each(names@)->List_0 =~= listed_names(names_of(all))->List_0); }
                let node = plan.project(set, names);
                proof! { assert(is_node(node.formal(), "map"@, map_members(from, all, "keep"@, names_of(all)))); }
                node.at(at, &[])
            }
            Self::Unselect(names) => without(plan, names, at),
            Self::Write(table, set, joined) => {
                if set.is_empty() {
                    plan.write(&table).at(at, &[])
                } else if joined.is_empty() {
                    proof_decl! { let ghost all = set@; }
                    let names = names_in(&set);
                    proof! { assert(texts_of(names@) =~= names_of(all)); }
                    let sets = plan.map(set).at(at, &[]);
                    proof_decl! { let ghost sets_json = sets.formal(); }
                    let row = sets.write(&table).at(at, &[]);
                    proof! {
                        assert(is_step(sets_json, "map"@, set_members(plan.formal(), all)));
                        assert(is_step(row.formal(), "write"@, write_members(sets_json, table@)));
                    }
                    without(row, names, at)
                } else {
                    written_beside(plan, &table, set, &joined, at)
                }
            }
            Self::Export(of) => Plan::boxed(of, vec![plan], BoxRows::Each)
                .sets(Vec::new())
                .at(at, &[]),
            Self::Option(of) => Plan::boxed(of, vec![plan], BoxRows::Any).at(at, &[]),
            Self::Suppression(of) => Plan::boxed(of, vec![plan], BoxRows::Some)
                .sets(Vec::new())
                .at(at, &[]),
        }
    }
}

/// The rows of `plan` without these columns.
#[verus_spec(r =>
    ensures
        is_step(
            r.formal(),
            "map"@,
            map_members(plan.formal(), Seq::empty(), "drop"@, texts_of(names@)),
        ),
)]
fn without(plan: Plan, names: Vec<String>, at: ByteSpan) -> Plan {
    proof! { assert(each(names@)->List_0 =~= listed_names(texts_of(names@))->List_0); }
    proof_decl! { let ghost members = map_members(plan.formal(), Seq::empty(), "drop"@, texts_of(names@)); }
    let node = plan.without(names);
    proof! { assert(is_node(node.formal(), "map"@, members)); }
    node.at(at, &[])
}

/// Whether one of some columns has this name.
#[verus_spec(r =>
    ensures
        r == (exists|k: int| 0 <= k < set@.len() && (#[trigger] set@[k]).0@ == name@),
)]
pub(super) fn has_column(set: &[(String, Term)], name: &str) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= set@.len(),
            forall|k: int| 0 <= k < i ==> (#[trigger] set@[k]).0@ != name@,
        decreases set@.len() - i,
    ))]
    while i < set.len() {
        if set[i].0.as_str() == name {
            return true;
        }
        i += 1;
    }
    false
}

/// The names of some columns.
#[verus_spec(r =>
    ensures
        texts_of(r@) == names_of(set@),
)]
fn names_in(set: &[(String, Term)]) -> Vec<String> {
    let mut names: Vec<String> = Vec::with_capacity(set.len());
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= set@.len(),
            names@.len() == i,
            forall|k: int| 0 <= k < i ==> (#[trigger] names@[k])@ == set@[k].0@,
        decreases set@.len() - i,
    ))]
    while i < set.len() {
        names.push(set[i].0.clone());
        i += 1;
    }
    proof! { assert(texts_of(names@) =~= names_of(set@)); }
    names
}

/// The rows of `plan`, sent to a table that they were joined with: its columns that the
/// join made are put aside while the rows are sent, and are there again after it.
#[verus_spec(r =>
    ensures
        is_written_beside(r.formal(), plan.formal(), table@, set@, texts_of(joined@)),
)]
#[cfg_attr(
    not(verus_keep_ghost),
    expect(clippy::too_many_lines, reason = "one walk, with its proof")
)]
fn written_beside(
    plan: Plan,
    table: &str,
    mut set: Vec<(String, Term)>,
    joined: &[String],
    at: ByteSpan,
) -> Plan {
    proof_decl! { let ghost all = set@; }
    proof_decl! { let ghost kept = |name: Text| !texts_of(joined@).contains(name); }
    let mut names: Vec<String> = Vec::new();
    let mut i = 0;
    proof! {
        reveal(Seq::filter);
        assert(names_of(all).take(0).filter(kept) =~= Seq::<Text>::empty());
        assert(texts_of(names@) =~= Seq::<Text>::empty());
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= set@.len(),
            set@ == all,
            kept == (|name: Text| !texts_of(joined@).contains(name)),
            texts_of(names@) == names_of(all).take(i as int).filter(kept),
        decreases set@.len() - i,
    ))]
    while i < set.len() {
        let name = &set[i].0;
        let there = has_name(joined, name.as_str());
        proof_decl! { let ghost before = names@; }
        proof! {
            reveal(Seq::filter);
            assert(there == texts_of(joined@).contains(name@)) by {
                if there {
                    let k = choose|k: int| 0 <= k < joined@.len() && (#[trigger] joined@[k])@ == name@;
                    assert(texts_of(joined@)[k] == name@);
                }
                if texts_of(joined@).contains(name@) {
                    let k = texts_of(joined@).index_of(name@);
                    assert(joined@[k]@ == name@);
                }
            }
            assert(names_of(all).take(i + 1).drop_last() =~= names_of(all).take(i as int));
            assert(names_of(all).take(i + 1).last() == name@);
            if there {
                assert(names_of(all).take(i + 1).filter(kept) == names_of(all).take(i as int).filter(kept));
            }
        }
        if !there {
            names.push(name.clone());
            proof! {
                assert(texts_of(names@) =~= texts_of(before).push(name@));
                assert(texts_of(names@) =~= names_of(all).take(i + 1).filter(kept));
            }
        }
        i += 1;
    }
    proof! { assert(names_of(all).take(i as int) =~= names_of(all)); }
    proof_decl! { let ghost stay = names_of(all).filter(kept); }
    let mut back: Vec<(String, Term)> = Vec::new();
    let mut k = 0;
    proof! { assert(texts_of(joined@).take(0).map_values(|n: Text| put_aside(n)) =~= Seq::<Text>::empty()); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            k <= joined@.len(),
            set@.len() == all.len() + k,
            set@.take(all.len() as int) == all,
            forall|m: int| 0 <= m < k ==> (#[trigger] set@[all.len() + m]).0@ == put_aside(joined@[m]@)
                && reads(set@[all.len() + m].1, means::Term::Field(joined@[m]@, None)),
            back@.len() == k,
            forall|m: int| 0 <= m < k ==> (#[trigger] back@[m]).0@ == joined@[m]@ && reads(
                back@[m].1,
                means::Term::Field(put_aside(joined@[m]@), None),
            ),
            texts_of(names@) == stay + texts_of(joined@).take(k as int).map_values(|n: Text| put_aside(n)),
        decreases joined@.len() - k,
    ))]
    while k < joined.len() {
        let name = joined[k].as_str();
        proof! { reveal_strlit("$joined."); }
        let mut aside = String::from_str("$joined.");
        aside.push_str(name);
        proof_decl! { let ghost (before_set, before_names, before_back) = (set@, names@, back@); }
        let made = Term::field(name, None);
        let read = made.again().at(at, &[]);
        proof! { lemma_placed(read, made, means::Term::Field(name@, None)); }
        set.push((aside.clone(), read));
        let made = Term::field(aside.as_str(), None);
        let again = made.again().at(at, &[]);
        proof! { lemma_placed(again, made, means::Term::Field(aside@, None)); }
        back.push((joined[k].clone(), again));
        names.push(aside);
        proof! {
            assert(set@.take(all.len() as int) =~= before_set.take(all.len() as int));
            assert forall|m: int| 0 <= m < k + 1 implies (#[trigger] set@[all.len() + m]).0@ == put_aside(joined@[m]@)
                && reads(set@[all.len() + m].1, means::Term::Field(joined@[m]@, None)) by {
                if m < k {
                    assert(set@[all.len() + m] == before_set[all.len() + m]);
                }
            }
            assert forall|m: int| 0 <= m < k + 1 implies (#[trigger] back@[m]).0@ == joined@[m]@ && reads(
                back@[m].1,
                means::Term::Field(put_aside(joined@[m]@), None),
            ) by {
                if m < k {
                    assert(back@[m] == before_back[m]);
                }
            }
            assert(texts_of(names@) =~= texts_of(before_names).push(put_aside(joined@[k as int]@)));
            assert(texts_of(joined@).take(k + 1).map_values(|n: Text| put_aside(n))
                =~= texts_of(joined@).take(k as int).map_values(|n: Text| put_aside(n)).push(put_aside(joined@[k as int]@)));
        }
        k += 1;
    }
    proof! { assert(texts_of(joined@).take(k as int) =~= texts_of(joined@)); }
    proof_decl! { let ghost (wide, returned) = (set@, back@); }
    let sets = plan.map(set).at(at, &[]);
    proof_decl! { let ghost sets_json = sets.formal(); }
    let stored = sets.write(table).at(at, &[]);
    proof_decl! { let ghost stored_json = stored.formal(); }
    let held = stored.map(back).at(at, &[]);
    proof_decl! { let ghost held_json = held.formal(); }
    proof_decl! { let ghost gone = texts_of(names@); }
    let r = without(held, names, at);
    proof! {
        assert(is_step(sets_json, "map"@, set_members(plan.formal(), wide)));
        assert(is_step(stored_json, "write"@, write_members(sets_json, table@)));
        assert(is_step(held_json, "map"@, set_members(stored_json, returned)));
        assert(is_step(r.formal(), "map"@, map_members(held_json, Seq::empty(), "drop"@, gone)));
        assert(beside_set(wide, all, texts_of(joined@)));
        assert(back_set(returned, texts_of(joined@)));
    }
    r
}

verus! {

/// Whether one input, this one, is not a data table.
pub(super) open spec fn only_own(l: Lowering, n: int) -> bool {
    &&& 0 <= n < l.inputs@.len()
    &&& !(l.inputs@[n].source is Table)
    &&& forall|k: int|
        0 <= k < l.inputs@.len() && k != n ==> (#[trigger] l.inputs@[k]).source is Table
}

/// The value of the last setting of an option that has one.
pub(super) open spec fn option_said(options: Seq<Setting>, name: Text) -> Option<(ByteSpan, String)>
    decreases options.len(),
{
    if options.len() == 0 {
        None
    } else if options.last().name@ == name && options.last().value is Some {
        options.last().value
    } else {
        option_said(options.drop_last(), name)
    }
}

} // verus!
verus! {

/// No fewer than no options are unknown.
proof fn lemma_unknown_some(options: Seq<Setting>)
    ensures
        unknown_options(options) >= 0,
    decreases options.len(),
{
    if options.len() > 0 {
        lemma_unknown_some(options.drop_last());
    }
}

/// What an option that is said was written as by a setting of it.
pub(super) proof fn lemma_option_written(options: Seq<Setting>, name: Text)
    requires
        option_said(options, name) is Some,
    ensures
        exists|i: int|
            0 <= i < options.len() && (#[trigger] options[i]).name@ == name && options[i].value
                == option_said(options, name),
    decreases options.len(),
{
    if !(options.last().name@ == name && options.last().value is Some) {
        let rest = options.drop_last();
        lemma_option_written(rest, name);
        let i = choose|i: int|
            0 <= i < rest.len() && (#[trigger] rest[i]).name@ == name && rest[i].value
                == option_said(rest, name);
        assert(options[i] == rest[i]);
    } else {
        assert(options[options.len() - 1] == options.last());
    }
}

} // verus!

/// `write_row`, in any case of its letters.
#[verus_verify]
#[verus_spec(r =>
    ensures
        r == (fold(Case::Ascii, function@) == "write_row"@),
)]
fn is_write_row(function: &str) -> bool {
    proof! { reveal_strlit("write_row"); }
    if function.unicode_len() != 9 {
        proof! { assert(fold(Case::Ascii, function@).len() != "write_row"@.len()); }
        return false;
    }
    let is = matches!(function.get_char(0), 'w' | 'W')
        && matches!(function.get_char(1), 'r' | 'R')
        && matches!(function.get_char(2), 'i' | 'I')
        && matches!(function.get_char(3), 't' | 'T')
        && matches!(function.get_char(4), 'e' | 'E')
        && function.get_char(5) == '_'
        && matches!(function.get_char(6), 'r' | 'R')
        && matches!(function.get_char(7), 'o' | 'O')
        && matches!(function.get_char(8), 'w' | 'W');
    proof! {
        let folded = fold(Case::Ascii, function@);
        assert forall|k: int| 0 <= k < 9 implies #[trigger] folded[k] == ascii_lower(function@[k]) by {}
        assert(folded[0] == ascii_lower(function@[0]));
        assert(folded[5] == ascii_lower(function@[5]));
        if is {
            assert(folded =~= "write_row"@);
        } else if folded == "write_row"@ {
            assert(folded[1] == 'r' && folded[2] == 'i' && folded[3] == 't' && folded[4] == 'e');
            assert(folded[6] == 'r' && folded[7] == 'o' && folded[8] == 'w');
        }
    }
    is
}

/// A literal `true` of an option, in any case of its letters.
#[verus_verify]
#[verus_spec(r =>
    ensures
        r == (fold(Case::Ascii, of.1@) == "true"@),
)]
pub(super) fn is_true(of: &(ByteSpan, String)) -> bool {
    let value = of.1.as_str();
    proof! { reveal_strlit("true"); }
    if value.unicode_len() != 4 {
        proof! { assert(fold(Case::Ascii, value@).len() != "true"@.len()); }
        return false;
    }
    let is = matches!(value.get_char(0), 't' | 'T')
        && matches!(value.get_char(1), 'r' | 'R')
        && matches!(value.get_char(2), 'u' | 'U')
        && matches!(value.get_char(3), 'e' | 'E');
    proof! {
        let folded = fold(Case::Ascii, value@);
        assert(folded[0] == ascii_lower(value@[0]));
        assert(folded[1] == ascii_lower(value@[1]));
        assert(folded[2] == ascii_lower(value@[2]));
        assert(folded[3] == ascii_lower(value@[3]));
        if is {
            assert(folded =~= "true"@);
        }
    }
    is
}

impl Lowering<'_, '_> {
    #[verus_verify]
    #[verus_spec(r =>
        ensures
            match r {
                Some(v) => option_said(parts.options@, name@) == Some(*v),
                None => option_said(parts.options@, name@) is None,
            },
    )]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(clippy::collapsible_if, reason = "Verus reads no let chains")
    )]
    pub(super) fn option<'p>(
        &self,
        parts: &'p Query,
        name: &str,
    ) -> Option<&'p (ByteSpan, String)> {
        let mut i = parts.options.len();
        proof! { assert(parts.options@.take(i as int) =~= parts.options@); }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= parts.options@.len(),
                option_said(parts.options@, name@) == option_said(parts.options@.take(i as int), name@),
            decreases i,
        ))]
        while i > 0 {
            i -= 1;
            proof! {
                assert(parts.options@.take(i + 1).drop_last() =~= parts.options@.take(i as int));
            }
            let one = &parts.options[i];
            let matching = one.name.as_str() == name;
            if matching {
                if let Some(value) = &one.value {
                    return Some(value);
                }
            }
        }
        None
    }

    /// `dedup`, `order`, `limit`, `select`, `export` and the options, each with
    /// what it reads. The plan of the rows is made after this, so that they have
    /// the columns read here.
    #[verus_verify]
    #[verus_spec(r =>
        ensures
            tail_gives(*old(self), *final(self), *parts, grouped, r@),
    )]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(clippy::too_many_lines, reason = "one walk, with its proof")
    )]
    pub(super) fn tail(&mut self, parts: &Query, grouped: bool) -> Vec<(After, ByteSpan)> {
        let ctx = if grouped { Ctx::Grouped } else { Ctx::Above };
        let mut steps = Vec::new();
        proof_decl! { let ghost first = *self; }
        self.deduped(parts, ctx, &mut steps);
        let deduplicated = steps.len();
        proof_decl! { let ghost (kept, mid) = (steps@, *self); }
        let order = self.sorted(parts, ctx, &mut steps);
        proof_decl! { let ghost ordered = steps@; }
        // Before `select`, which may leave out what is sent to a table.
        let mut i = 0;
        proof! { assert(steps@.take(ordered.len() as int) =~= ordered); }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= parts.export@.len(),
                steps@.len() == ordered.len() + i,
                steps@.take(ordered.len() as int) == ordered,
                forall|k: int| ordered.len() <= k < steps@.len() ==> (#[trigger] steps@[k]).0 is Export
                    || steps@[k].0 is Write,
            decreases parts.export@.len() - i,
        ))]
        while i < parts.export.len() {
            let statement = &parts.export[i];
            self.session.stage(statement.at);
            let write = self.exported(statement, ctx);
            proof_decl! { let ghost had = steps@; }
            steps.push((write, self.session.place(statement.at)));
            proof! { assert(steps@.take(ordered.len() as int) =~= had.take(ordered.len() as int)); }
            i += 1;
        }
        proof_decl! { let ghost (sent, shown_from) = (steps@, self.staged); }
        self.columns(parts, ctx, &mut steps);
        proof_decl! { let ghost shown = steps@; }
        self.options(parts, &mut steps);
        proof_decl! {
            let ghost all = steps@;
            let ghost sorted_of = ordered.skip(kept.len() as int);
            let ghost export_of = sent.skip(ordered.len() as int);
            let ghost shown_of = shown.skip(sent.len() as int);
            let ghost options_of = all.skip(shown.len() as int);
            let ghost mut once_of: Seq<(After, ByteSpan)> = Seq::empty();
            let ghost mut last = *self;
        }
        proof! {
            assert(ordered =~= kept + sorted_of);
            assert(sent =~= ordered + export_of);
            assert(shown =~= sent + shown_of);
            lemma_unknown_some(parts.options@);
            assert(all.take(shown.len() as int) == shown);
            assert forall|k: int| 0 <= k < shown.len() implies #[trigger] all[k] == shown[k] by {
                assert(all.take(shown.len() as int)[k] == all[k]);
            }
            assert(all =~= shown + options_of);
            let unknown = unknown_options(parts.options@);
            assert forall|k: int| 0 <= k < unknown implies (#[trigger] options_of[k]).0 is Option by {
                lemma_unknown_some(parts.options@);
                assert(options_of[k] == all[shown.len() + k]);
            }
            lemma_unknown_some(parts.options@);
            if option_said(parts.options@, "suppression_window"@) is Some {
                assert(options_of.last() == all.last());
            }
            assert(shown_steps(shown_from, *parts, shown_of));
            assert(all =~= kept + once_of + sorted_of + export_of + shown_of + options_of);
            assert forall|k: int| 0 <= k < sorted_of.len() implies (#[trigger] sorted_of[k]).0 is Keep by {
                assert(sorted_of[k] == ordered[kept.len() + k]);
            }
            assert forall|k: int| 0 <= k < export_of.len() implies (#[trigger] export_of[k]).0 is Export
                || export_of[k].0 is Write by {
                assert(export_of[k] == sent[ordered.len() + k]);
            }
        }
        // The page: the copies of an event are transient, and the event matches
        // as a whole. `dedup` reads the copies, and `limit` counts what is left
        // of them, each where the first sorts of those that `dedup` left.
        let copies = self.copies();
        proof_decl! { let ghost asked = *self; }
        if copies {
            let place = self.session.place(parts.at);
            let mut per: Vec<Term> = Vec::new();
            let mut input = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    input <= self.inputs@.len(),
                    per@.len() == input,
                decreases self.inputs@.len() - input,
            ))]
            while input < self.inputs.len() {
                per.push(self.identity(input).at(place, &[]));
                input += 1;
            }
            proof_decl! { let ghost identities = per@.len(); }
            per.append(&mut self.shown_of_a_copy(parts, ctx, place));
            proof_decl! { let ghost told = per@.len(); }
            let once = After::Keep(1, Keys::by(per, MissingKey::Same), order);
            proof_decl! { let ghost made = (once, place); }
            steps.insert(deduplicated, (once, place));
            proof! {
                once_of = seq![made];
                assert(steps@ =~= kept + once_of + sorted_of + export_of + shown_of + options_of);
            }
        }
        proof_decl! { let ghost raw = steps@; }
        proof! {
            last = *self;
            assert(raw == kept + once_of + sorted_of + export_of + shown_of + options_of);
        }
        if matches!(ctx, Ctx::Above) {
            self.keep_joined(&mut steps);
            proof_decl! { let ghost joined = steps@; }
            if parts.select.is_empty() {
                let place = self.session.place(parts.at);
                let own = self.beside_tables();
                if let Some(own) = own {
                    self.shown_alone(own, place, &mut steps);
                }
                proof! { assert(alone_said(*self, own, place, joined, steps@)); }
            }
            proof! {
                assert(joined.len() == raw.len());
                assert(forall|k: int| 0 <= k < raw.len() ==> joined_said(*self, raw[k], #[trigger] joined[k]));
                assert(parts.select@.len() > 0 ==> steps@ == joined);
                assert(parts.select@.len() == 0 ==> exists|own: Option<usize>, at: ByteSpan|
                    #[trigger] alone_said(*self, own, at, joined, steps@));
                assert(said_above(*self, *parts, raw, steps@));
            }
        }
        proof! {
            assert(ctx == ctx_of(grouped));
            assert(in_sections(first, *parts, grouped, asked, copies, kept, once_of, sorted_of, export_of, shown_of, options_of));
            let whole = kept + once_of + sorted_of + export_of + shown_of + options_of;
            assert(whole == raw);
            lemma_tail_gives(first, *self, *parts, grouped, asked, copies, kept, once_of, sorted_of, export_of, shown_of, options_of, steps@);
        }
        steps
    }

    /// What a row shows or writes that its event does not decide alone: its
    /// outcomes, what `export` sends, and what `select` shows, but for a list,
    /// which it shows whole. A page has a search that "captures unique
    /// combinations" of a repeated field's variable with others, so copies that
    /// show different values are a row each. An outcome counts also where
    /// `select` leaves it out, as `select` only changes what is displayed.
    #[verus_verify]
    #[verus_spec(r =>
        ensures
            r@.len() >= old(self).defined.entries().len(),
            forall|k: int| 0 <= k < old(self).defined.entries().len() ==> reads(
                #[trigger] r@[k],
                means::Term::Field(old(self).defined.entries()[k].0@, None),
            ),
            exists|held: Seq<bool>|
                #![trigger unheld(selected(*old(self), *parts), held)]
                {
                    let listed = selected(*old(self), *parts);
                    let all = unheld(listed, held) + sent(parts.export@);
                    let n = old(self).defined.entries().len() as int;
                    &&& held.len() == listed.len()
                    &&& forall|k: int| 0 <= k < listed.len() ==> contained(
                        *old(self),
                        listed[k],
                        #[trigger] held[k],
                    )
                    &&& r@.len() == n + all.len()
                    &&& proved_in(*old(self)) && list_covered(all) ==> grows(*old(self), *final(self))
                        && terms_worth(
                        *old(self),
                        *final(self),
                        ctx,
                        r@.subrange(n, r@.len() as int),
                        all,
                        false,
                    )
                },
    )]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(clippy::too_many_lines, reason = "one walk, with its proof")
    )]
    fn shown_of_a_copy(&mut self, parts: &Query, ctx: Ctx, place: ByteSpan) -> Vec<Term> {
        let mut per: Vec<Term> = Vec::new();
        let defined = self.defined.all();
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= defined@.len(),
                per@.len() == i,
                forall|k: int| 0 <= k < i ==> reads(
                    #[trigger] per@[k],
                    means::Term::Field(defined@[k].0@, None),
                ),
            decreases defined@.len() - i,
        ))]
        while i < defined.len() {
            let made = Term::field(defined[i].0.as_str(), None);
            let placed = made.again().at(place, &[]);
            proof! { lemma_placed(placed, made, means::Term::Field(defined@[i as int].0@, None)); }
            per.push(placed);
            i += 1;
        }
        // What a stage shows changes no row of it.
        let staged = self.staged;
        let mut listed: Vec<&Part> = Vec::new();
        let mut s = 0;
        proof_decl! {
            let ghost first = *self;
            let ghost mut held: Seq<bool> = Seq::empty();
            let ghost mut gone: Seq<Part> = Seq::empty();
        }
        proof! {
            assert(parts.select@.take(0) =~= Seq::empty());
            lemma_listed_none(parts.select@.take(0));
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                s <= parts.select@.len(),
                *self == first,
                staged == first.staged,
                gone == (if staged { Seq::<Part>::empty() } else { listed_of(parts.select@.take(s as int)) }),
                held.len() == gone.len(),
                forall|k: int| 0 <= k < gone.len() ==> contained(first, gone[k], #[trigger] held[k]),
                listed@.map_values(|p: &Part| *p) == unheld(gone, held),
            decreases parts.select@.len() - s,
        ))]
        while s < parts.select.len() && !staged {
            let section = &parts.select[s];
            let mut p = 0;
            proof_decl! { let ghost done = listed_of(parts.select@.take(s as int)); }
            proof! { assert(done + section.of@.take(0) =~= done); }
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    p <= section.of@.len(),
                    *self == first,
                    gone == done + section.of@.take(p as int),
                    held.len() == gone.len(),
                    forall|k: int| 0 <= k < gone.len() ==> contained(first, gone[k], #[trigger] held[k]),
                    listed@.map_values(|p: &Part| *p) == unheld(gone, held),
                decreases section.of@.len() - p,
            ))]
            while p < section.of.len() {
                let part = &section.of[p];
                let whole = self.container(part).is_some();
                proof_decl! { let ghost (had, before, flags) = (listed@, gone, held); }
                if !whole {
                    listed.push(part);
                }
                proof! {
                    gone = before.push(*part);
                    held = flags.push(whole);
                    assert(gone.drop_last() =~= before);
                    assert(held.drop_last() =~= flags);
                    assert(listed@.map_values(|p: &Part| *p) =~= unheld(gone, held));
                    assert(gone =~= done + section.of@.take(p + 1));
                    assert forall|k: int| 0 <= k < gone.len() implies contained(first, gone[k], #[trigger] held[k]) by {
                        if k < before.len() {
                            assert(held[k] == flags[k] && gone[k] == before[k]);
                        }
                    }
                }
                p += 1;
            }
            proof! {
                assert(section.of@.take(p as int) =~= section.of@);
                assert(parts.select@.take(s + 1) =~= parts.select@.take(s as int).push(*section));
                lemma_listed_more(parts.select@.take(s as int), *section);
            }
            s += 1;
        }
        proof! {
            if !staged {
                assert(parts.select@.take(s as int) =~= parts.select@);
            }
            assert(gone == selected(first, *parts));
        }
        let mut shown: Vec<Term> = Vec::new();
        let mut i = 0;
        proof_decl! {
            let ghost mine = listed@.map_values(|p: &Part| *p);
            let ghost whole = mine + sent(parts.export@);
            let ghost proved = proved_in(first) && list_covered(whole);
            let ghost mut read: Seq<Part> = Seq::empty();
        }
        proof! {
            lemma_grows_aside(first, *self);
            lemma_no_terms(first, first, ctx, false);
            assert(shown@ =~= Seq::<Term>::empty());
            assert(mine.take(0) =~= read);
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= listed@.len(),
                mine == listed@.map_values(|p: &Part| *p),
                whole == mine + sent(parts.export@),
                proved == (proved_in(first) && list_covered(whole)),
                read == mine.take(i as int),
                shown@.len() == i,
                proved ==> grows(first, *self) && proved_in(*self)
                    && terms_worth(first, *self, ctx, shown@, read, false),
            decreases listed@.len() - i,
        ))]
        while i < listed.len() {
            let part: &Part = listed[i];
            proof_decl! { let ghost (was, terms) = (*self, shown@); }
            let term = self.value(part, ctx, 0);
            proof_decl! { let ghost made = term; }
            shown.push(term);
            proof! {
                assert(mine[i as int] == *part);
                if proved {
                    assert(whole[i as int] == *part);
                    assert(covered(whole[i as int], 0));
                    lemma_one_more(first, was, *self, ctx, terms, read, made, made, *part, false);
                }
                read = read.push(*part);
                assert(read =~= mine.take(i + 1));
            }
            i += 1;
        }
        let mut n = 0;
        proof! {
            assert(mine.take(i as int) =~= mine);
            assert(parts.export@.take(0) =~= Seq::empty());
            assert(mine + sent(parts.export@.take(0)) =~= mine);
            assert(parts.export@.take(parts.export@.len() as int) =~= parts.export@);
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                n <= parts.export@.len(),
                whole == mine + sent(parts.export@),
                proved == (proved_in(first) && list_covered(whole)),
                read == mine + sent(parts.export@.take(n as int)),
                shown@.len() == read.len(),
                proved ==> grows(first, *self) && proved_in(*self)
                    && terms_worth(first, *self, ctx, shown@, read, false),
            decreases parts.export@.len() - n,
        ))]
        while n < parts.export.len() {
            let line = &parts.export[n];
            proof_decl! { let ghost done = mine + sent(parts.export@.take(n as int)); }
            proof! {
                assert(parts.export@.take(n + 1).drop_last() =~= parts.export@.take(n as int));
                assert(parts.export@.take(n + 1).last() == *line);
                lemma_sent_within(parts.export@, n + 1);
            }
            if let Says::Part(Part {
                is: Kind::Write(call),
                ..
            }) = &line.says
            {
                let mut a = 0;
                proof! {
                    assert(call.args@.take(0) =~= Seq::empty());
                    assert(done + values_of(call.args@.take(0)) =~= done);
                }
                #[cfg_attr(verus_keep_ghost, verus_spec(
                    invariant
                        a <= call.args@.len(),
                        n < parts.export@.len(),
                        whole == mine + sent(parts.export@),
                        proved == (proved_in(first) && list_covered(whole)),
                        done + values_of(call.args@) == mine + sent(parts.export@.take(n + 1)),
                        (mine + sent(parts.export@.take(n + 1))).len() <= whole.len(),
                        forall|k: int| 0 <= k < (mine + sent(parts.export@.take(n + 1))).len()
                            ==> #[trigger] whole[k] == (mine + sent(parts.export@.take(n + 1)))[k],
                        read == done + values_of(call.args@.take(a as int)),
                        shown@.len() == read.len(),
                        proved ==> grows(first, *self) && proved_in(*self)
                            && terms_worth(first, *self, ctx, shown@, read, false),
                    decreases call.args@.len() - a,
                ))]
                while a < call.args.len() {
                    let argument = &call.args[a];
                    proof! {
                        assert(call.args@.take(a + 1).drop_last() =~= call.args@.take(a as int));
                        assert(call.args@.take(a + 1).last() == *argument);
                        lemma_valued_within(call.args@, a + 1);
                    }
                    proof! {
                        if argument.value is None {
                            assert(values_of(call.args@.take(a + 1)) =~= values_of(call.args@.take(a as int)));
                        }
                    }
                    if let Some(value) = argument.value.as_ref() {
                        proof_decl! { let ghost (was, terms) = (*self, shown@); }
                        let term = self.value(value, ctx, 0);
                        proof_decl! { let ghost made = term; }
                        shown.push(term);
                        proof! {
                            assert(values_of(call.args@.take(a + 1)) =~= values_of(call.args@.take(a as int)).push(*value));
                            let at = read.len() as int;
                            assert(values_of(call.args@)[values_of(call.args@.take(a as int)).len() as int] == *value);
                            assert((done + values_of(call.args@))[at] == *value);
                            assert(whole[at] == *value);
                            if proved {
                                assert(covered(whole[at], 0));
                                lemma_one_more(first, was, *self, ctx, terms, read, made, made, *value, false);
                            }
                            read = read.push(*value);
                            assert(read =~= done + values_of(call.args@.take(a + 1)));
                        }
                    }
                    a += 1;
                }
                proof! { assert(call.args@.take(a as int) =~= call.args@); }
            }
            n += 1;
        }
        proof_decl! { let ghost (terms, defines) = (shown@, per@); }
        per.append(&mut shown);
        proof! {
            assert(read == whole);
            let nd = defines.len() as int;
            assert(per@.subrange(nd, per@.len() as int) =~= terms);
            assert(unheld(selected(first, *parts), held) == mine);
        }
        per
    }

    /// A search of events beside data tables, with no `select`, shows the fields of its
    /// event under their own names, and the columns of the table that it reads: "the results
    /// reference the data table rows that are linked to the matching events" (UDM search). So
    /// the event's columns under its variable go, and of what `unselect` lists a field of the
    /// event goes by its own name. One step does both, after what `export` writes, and once all
    /// that the query reads is read.
    #[verus_verify]
    #[verus_spec(
        requires
            own < self.inputs@.len(),
        ensures
            shown_as_one(*self, own as int, at, old(steps)@, final(steps)@),
    )]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(clippy::too_many_lines, reason = "one walk, with its proof")
    )]
    fn shown_alone(&self, own: usize, at: ByteSpan, steps: &mut Vec<(After, ByteSpan)>) {
        proof! { reveal_strlit(""); assert(""@ =~= Seq::<char>::empty()); }
        let prefix = under(&self.inputs[own], "");
        let mut names = Names::none();
        // Where the step stands without an `unselect`: before the options' boxes.
        let mut place = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                place <= steps@.len(),
                forall|k: int| 0 <= k < place ==> !is_option_box((#[trigger] steps@[k]).0),
            invariant_except_break
                true,
            ensures
                place <= steps@.len(),
                is_first_box(steps@, place as int),
            decreases steps@.len() - place,
        ))]
        while place < steps.len() {
            if matches!(steps[place].0, After::Option(_) | After::Suppression(_)) {
                break;
            }
            place += 1;
        }
        let mut span = at;
        let mut i = 0;
        proof_decl! {
            let ghost was = steps@;
            let ghost first = place as int;
            let ghost shown = prefix@;
            let ghost mut j: int = 0;
        }
        proof! {
            assert(was.take(0) =~= Seq::empty());
            assert(was.skip(0) =~= was);
            assert(others(was.take(0)) + was.skip(0) =~= was);
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                0 <= j <= was.len(),
                shown == prefix@,
                is_first_box(was, first),
                i == others(was.take(j)).len(),
                steps@ == others(was.take(j)) + was.skip(j),
                match last_unselect(was.take(j)) {
                    Some((stood, said)) => place == stood && span == said,
                    None => place == first && span == at && others(was.take(j)) == was.take(j),
                },
                place <= i || (last_unselect(was.take(j)) is None && place == first),
                forall|name: Text| #[trigger] names.has(name) <==> bare_listed(was.take(j), shown, name),
            decreases was.len() - j,
        ))]
        while i < steps.len() {
            proof! {
                assert(steps@[i as int] == was[j]);
                assert(was.take(j + 1).drop_last() =~= was.take(j));
                assert(was.take(j + 1).last() == was[j]);
            }
            let said = steps[i].1;
            if let After::Unselect(listed) = &steps[i].0 {
                let mut k = 0;
                proof_decl! { let ghost had = names; }
                #[cfg_attr(verus_keep_ghost, verus_spec(
                    invariant
                        k <= listed@.len(),
                        shown == prefix@,
                        forall|name: Text| #[trigger] names.has(name) <==> had.has(name) || exists|m: int|
                            0 <= m < k && name == bare((#[trigger] listed@[m])@, shown),
                    decreases listed@.len() - k,
                ))]
                while k < listed.len() {
                    names.insert(bare_name(listed[k].as_str(), prefix.as_str()));
                    k += 1;
                }
                proof! {
                    lemma_bare_more(was.take(j), was[j], shown);
                    assert(was.take(j).push(was[j]) =~= was.take(j + 1));
                }
                place = i;
                span = said;
                steps.remove(i);
                proof! {
                    assert(others(was.take(j + 1)) == others(was.take(j)));
                    assert(steps@ =~= others(was.take(j + 1)) + was.skip(j + 1));
                }
            } else {
                proof! {
                    assert(others(was.take(j + 1)) == others(was.take(j)).push(was[j]));
                    assert(steps@ =~= others(was.take(j + 1)) + was.skip(j + 1));
                    lemma_bare_more(was.take(j), was[j], shown);
                    assert(was.take(j).push(was[j]) =~= was.take(j + 1));
                    if last_unselect(was.take(j)) is None {
                        assert(others(was.take(j + 1)) =~= was.take(j + 1));
                    }
                }
                i += 1;
            }
            proof! { j = j + 1; }
        }
        proof! {
            assert(was.skip(j).len() == 0);
            assert(was.take(j) =~= was);
        }
        let mut input = 0;
        proof_decl! { let ghost listed = names; let ghost mut unders: Seq<Vec<(String, Term)>> = Seq::empty(); }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                input <= self.inputs@.len(),
                own < self.inputs@.len(),
                unders.len() == input,
                forall|n: int| 0 <= n < input ==> call_ensures(
                    Lowering::under_name,
                    (self, n as usize, at),
                    #[trigger] unders[n],
                ),
                forall|name: Text| #[trigger] names.has(name) <==> listed.has(name)
                    || named_under(*self, own as int, unders, name),
            decreases self.inputs@.len() - input,
        ))]
        while input < self.inputs.len() {
            let made = under(&self.inputs[input], ROW);
            let columns = self.under_name(input, at);
            let mut c = 0;
            proof_decl! { let ghost had = names; }
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    c <= columns@.len(),
                    input < self.inputs@.len(),
                    made@ == above(self.inputs@[input as int], ROW@),
                    forall|name: Text| #[trigger] names.has(name) <==> had.has(name) || exists|m: int|
                        0 <= m < c && (#[trigger] columns@[m]).0@ == name && (input == own || name
                            == made@),
                decreases columns@.len() - c,
            ))]
            while c < columns.len() {
                if input == own || columns[c].0.as_str() == made.as_str() {
                    names.insert(columns[c].0.clone());
                }
                c += 1;
            }
            proof! {
                lemma_under_more(*self, own as int, unders, columns);
                unders = unders.push(columns);
            }
            input += 1;
        }
        proof_decl! { let ghost taken = names; }
        let names = names.listed();
        let place = if place < steps.len() {
            place
        } else {
            steps.len()
        };
        proof_decl! { let ghost all = names; }
        steps.insert(place, (After::Unselect(names), span));
        proof! {
            assert(shown == above(self.inputs@[own as int], Seq::empty()));
            assert forall|name: Text| #[trigger] is_listed(all@, name) <==> bare_listed(was, shown, name)
                || named_under(*self, own as int, unders, name) by {
                assert(taken.has(name) <==> listed.has(name) || named_under(*self, own as int, unders, name));
                assert(listed.has(name) <==> bare_listed(was, shown, name));
                assert(taken.has(name) <==> is_listed(all@, name));
            }
            assert(steps@ =~= others(was).insert(place as int, (After::Unselect(all), span)));
            let found = named_under(*self, own as int, unders, Seq::empty());
            let made = others(was).insert(place as int, (After::Unselect(all), span));
            assert(found || !found);
            assert(made.len() >= 0);
        }
    }

    /// Says of each write which of its columns a join has made: after all that
    /// the query reads is read.
    #[verus_verify]
    #[verus_spec(
        ensures
            final(steps)@.len() == old(steps)@.len(),
            forall|k: int| 0 <= k < old(steps)@.len() ==> joined_said(
                *self,
                old(steps)@[k],
                #[trigger] final(steps)@[k],
            ),
    )]
    fn keep_joined(&self, steps: &mut [(After, ByteSpan)]) {
        let mut made: Vec<String> = Vec::new();
        let mut input = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                input <= self.inputs@.len(),
                forall|name: Text| #[trigger] is_listed(made@, name) <==> made_below(*self, input as int, name),
            decreases self.inputs@.len() - input,
        ))]
        while input < self.inputs.len() {
            let columns = self.inputs[input].columns();
            let mut c = 0;
            proof_decl! { let ghost before = made@; }
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    input < self.inputs@.len(),
                    c <= columns@.len(),
                    made@.len() == before.len() + c,
                    forall|k: int| 0 <= k < before.len() ==> #[trigger] made@[k] == before[k],
                    forall|k: int| 0 <= k < c ==> (#[trigger] made@[before.len() + k])@ == carried_name(
                        *self,
                        input as int,
                        columns@[k]@,
                    ),
                decreases columns@.len() - c,
            ))]
            while c < columns.len() {
                let name = self.carried(input, columns[c].as_str());
                made.push(name);
                c += 1;
            }
            proof! {
                lemma_made_more(*self, input as int, before, made@, columns@);
            }
            input += 1;
        }
        proof_decl! { let ghost was = steps@; }
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= steps@.len(),
                steps@.len() == was.len(),
                forall|name: Text| #[trigger] is_listed(made@, name) <==> made_by_join(*self, name),
                forall|k: int| 0 <= k < i ==> joined_said(*self, was[k], #[trigger] steps@[k]),
                forall|k: int| i <= k < was.len() ==> #[trigger] steps@[k] == was[k],
            decreases was.len() - i,
        ))]
        while i < steps.len() {
            let (step, _) = &mut steps[i];
            if let After::Write(_, set, joined) = step {
                proof_with! { Ghost(*self) }
                add_made(set, &made, joined);
            }
            i += 1;
        }
    }

    /// The input of a search of single events or entities, alone or joined to data tables, and the
    /// fields of it that the page always returns. Of several events each field has the name of its
    /// variable, and the page names none of them.
    #[verus_verify]
    #[verus_spec(r =>
        ensures
            forall|k: int| 0 <= k < r.1@.len() ==> is_kept_field(#[trigger] r.1@[k]@),
            r.1@.len() > 0 ==> r.0 < self.inputs@.len() && (self.inputs@[r.0 as int].source is Events
                || self.inputs@[r.0 as int].source is Graph) && (forall|k: int|
                0 <= k < self.inputs@.len() && k != r.0 ==> (#[trigger] self.inputs@[k]).source is Table),
            forall|n: int| #[trigger]
                only_own(*self, n) ==> (self.inputs@[n].source is Events ==> r.0 == n && r.1@.len() == 1
                    && r.1@[0]@ == "metadata.enrichment_state"@) && (self.inputs@[n].source is Graph
                    ==> r.0 == n && r.1@.len() == 2 && r.1@[0]@ == "metadata.entity_type"@ && r.1@[1]@
                    == "metadata.interval.start_time"@),
    )]
    fn mandatory(&self) -> (usize, &'static [&'static str]) {
        let mut only: Option<usize> = None;
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= self.inputs@.len(),
                only matches Some(n) ==> n < i && !(self.inputs@[n as int].source is Table),
                forall|k: int| 0 <= k < i && only != Some(k as usize)
                    ==> (#[trigger] self.inputs@[k]).source is Table,
            decreases self.inputs@.len() - i,
        ))]
        while i < self.inputs.len() {
            if !matches!(self.inputs[i].source, Source::Table(_)) {
                if only.is_some() {
                    return (0, &[]);
                }
                only = Some(i);
            }
            i += 1;
        }
        let Some(n) = only else {
            return (0, &[]);
        };
        match self.inputs[n].source {
            Source::Events => (n, &["metadata.enrichment_state"]),
            Source::Graph => (n, &["metadata.entity_type", "metadata.interval.start_time"]),
            _ => (0, &[]),
        }
    }

    /// The fields that a search returns whatever `select` lists, beside those that it does.
    #[verus_verify]
    #[verus_spec(
        ensures
            final(set)@.len() >= old(set)@.len(),
            final(set)@.take(old(set)@.len() as int) == old(set)@,
            forall|n: int| #[trigger] only_own(*old(self), n) && old(self).inputs@[n].source is Events
                ==> has_named(final(set)@, "metadata.enrichment_state"@),
            forall|n: int| #[trigger] only_own(*old(self), n) && old(self).inputs@[n].source is Graph
                ==> has_named(final(set)@, "metadata.entity_type"@) && has_named(
                final(set)@,
                "metadata.interval.start_time"@,
            ),
    )]
    fn keep_mandatory(&mut self, set: &mut Vec<(String, Term)>, at: ByteSpan) {
        let place = self.session.place(at);
        let (input, kept) = self.mandatory();
        proof_decl! { let ghost was = *self; }
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= kept@.len(),
                kept@.len() > 0 ==> input < self.inputs@.len(),
                self.inputs@.len() == was.inputs@.len(),
                set@.len() >= old(set)@.len(),
                set@.take(old(set)@.len() as int) == old(set)@,
                forall|k: int| 0 <= k < i ==> has_named(set@, (#[trigger] kept@[k])@),
            decreases kept@.len() - i,
        ))]
        while i < kept.len() {
            let name = kept[i];
            proof_decl! { let ghost k0 = i as int; }
            i += 1;
            if has_column(set, name) {
                continue;
            }
            let mut column = String::from_str("$whole.");
            column.push_str(name);
            let one = &mut self.inputs[input];
            if matches!(one.source, Source::Graph) {
                one.table.insert(name.to_owned());
            }
            one.set(0, column.as_str(), Term::field(name, None).at(place, &[]));
            let value = self
                .named(input, column.as_str(), Ctx::Above)
                .at(place, &[]);
            proof_decl! { let ghost before = set@; }
            set.push((name.to_owned(), value));
            proof! {
                assert(set@.take(old(set)@.len() as int) =~= before.take(old(set)@.len() as int));
                assert(set@[before.len() as int].0@ == name@);
                assert forall|k: int| 0 <= k < i implies has_named(set@, (#[trigger] kept@[k])@) by {
                    if k < k0 {
                        assert(has_named(before, kept@[k]@));
                        let j = choose|j: int| 0 <= j < before.len() && (#[trigger] before[j]).0@ == kept@[k]@;
                        assert(set@[j] == before[j]);
                    } else {
                        assert(set@[before.len() as int].0@ == kept@[k]@);
                    }
                }
            }
        }
        proof! {
            assert(set@.take(old(set)@.len() as int) =~= old(set)@);
            assert forall|n: int| #[trigger] only_own(was, n) && was.inputs@[n].source is Events implies has_named(
                set@,
                "metadata.enrichment_state"@,
            ) by {
                assert(has_named(set@, kept@[0]@));
            }
            assert forall|n: int| #[trigger] only_own(was, n) && was.inputs@[n].source is Graph implies has_named(
                set@,
                "metadata.entity_type"@,
            ) && has_named(set@, "metadata.interval.start_time"@) by {
                assert(has_named(set@, kept@[0]@));
                assert(has_named(set@, kept@[1]@));
            }
        }
    }

    /// The columns of events that `unselect` names. Of a map or a repeated field they are
    /// the whole and those that the query made of its keys and elements.
    #[verus_verify]
    #[verus_spec(r =>
        ensures
            *final(self) == *old(self),
            exists|of_parts: Seq<Left>|
                #![trigger all_left(*old(self), of@, of_parts)]
                all_left(*old(self), of@, of_parts) && forall|name: Text|
                    #[trigger] is_listed(r@, name) <==> names_left(*old(self), of_parts, name)
                        && !is_mandatory_name(*old(self), name),
    )]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(clippy::too_many_lines, reason = "one walk, with its proof")
    )]
    fn left_above(&mut self, of: &[Part]) -> Vec<String> {
        let mut names: Vec<String> = Vec::new();
        // For each input, the wholes that are listed of it.
        let mut fields: Vec<Names> = Vec::new();
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                *self == *old(self),
                fields@.len() <= self.inputs@.len(),
                forall|i: int, w: Text| 0 <= i < fields@.len() ==> !#[trigger] fields@[i].has(w),
            decreases self.inputs@.len() - fields@.len(),
        ))]
        while fields.len() < self.inputs.len() {
            fields.push(Names::none());
        }
        let mut k = 0;
        proof_decl! { let ghost mut of_parts: Seq<Left> = Seq::empty(); }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                *self == *old(self),
                k <= of@.len(),
                fields@.len() == self.inputs@.len(),
                of_parts.len() == k,
                forall|m: int| 0 <= m < k ==> is_left(*self, of@[m], #[trigger] of_parts[m]),
                forall|name: Text| #[trigger] is_listed(names@, name) <==> has_name_left(of_parts, name),
                forall|i: int, w: Text| 0 <= i < fields@.len() ==> (#[trigger] fields@[i].has(w)
                    <==> has_whole_left(of_parts, i, w)),
            decreases of@.len() - k,
        ))]
        while k < of.len() {
            let e = &of[k];
            let container = self.container(e);
            proof_decl! { let ghost shown = container; }
            let whole = match container {
                Some(found) => Some(found),
                None => self.locate(e),
            };
            proof_decl! {
                let ghost (before, had) = (of_parts, names@);
                let ghost held = fields@;
                let ghost mut one = Left::Nothing;
            }
            match whole {
                Some((input, path)) => {
                    let written = fields::written(path.steps.as_slice());
                    proof! {
                        one = Left::Whole(input as int, written@);
                        if shown is None && e.is is Field {
                            assert(all_said(path.steps@) == all_said(path.steps@));
                        }
                    }
                    fields[input].insert(written);
                }
                // One of an event that nothing reads is no column at all.
                None => match &e.is {
                    Kind::Field(path) => {
                        if let Some(column) = self.grouped_by(path) {
                            let column = column.to_owned();
                            proof! { one = Left::Name(column@); }
                            names.push(column);
                        }
                    }
                    _ => {
                        let column = self.column_name(e);
                        proof! { one = Left::Name(column@); }
                        names.push(column);
                    }
                },
            }
            proof! {
                of_parts = before.push(one);
                assert(is_left(*self, *e, one));
                assert forall|m: int| 0 <= m < k + 1 implies is_left(*self, of@[m], #[trigger] of_parts[m]) by {
                    if m < k {
                        assert(of_parts[m] == before[m]);
                    }
                }
                lemma_left_more(before, one);
                if one matches Left::Name(n) {
                    assert(names@.take(had.len() as int) =~= had);
                    lemma_listed_push(had, names@);
                }
                assert forall|name: Text| #[trigger] is_listed(names@, name) <==> has_name_left(of_parts, name) by {
                    assert(is_listed(had, name) <==> has_name_left(before, name));
                }
                assert forall|i: int, w: Text| 0 <= i < fields@.len() implies (#[trigger] fields@[i].has(w)
                    <==> has_whole_left(of_parts, i, w)) by {
                    assert(held[i].has(w) <==> has_whole_left(before, i, w));
                }
            }
            k += 1;
        }
        let mut input = 0;
        proof! { assert(of@.len() == of_parts.len()); }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                *self == *old(self),
                input <= self.inputs@.len(),
                fields@.len() == self.inputs@.len(),
                forall|i: int, w: Text| 0 <= i < fields@.len() ==> (#[trigger] fields@[i].has(w)
                    <==> has_whole_left(of_parts, i, w)),
                forall|name: Text| #[trigger] is_listed(names@, name) <==> has_name_left(of_parts, name)
                    || part_below(*self, of_parts, input as int, name),
            decreases self.inputs@.len() - input,
        ))]
        while input < self.inputs.len() {
            let columns = self.inputs[input].columns();
            let mut c = 0;
            proof_decl! { let ghost had = names@; }
            proof! {
                assert forall|name: Text| !#[trigger] part_among(*self, of_parts, input as int, columns@.take(0), name) by {}
            }
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    *self == *old(self),
                    input < self.inputs@.len(),
                    fields@.len() == self.inputs@.len(),
                    c <= columns@.len(),
                    forall|i: int, w: Text| 0 <= i < fields@.len() ==> (#[trigger] fields@[i].has(w)
                        <==> has_whole_left(of_parts, i, w)),
                    forall|name: Text| #[trigger] is_listed(names@, name) <==> is_listed(had, name)
                        || part_among(*self, of_parts, input as int, columns@.take(c as int), name),
                decreases columns@.len() - c,
            ))]
            while c < columns.len() {
                let name = columns[c].as_str();
                let under = fields::without_places(name);
                let part = name != under.as_str() && fields[input].contains(under.as_str());
                proof_decl! { let ghost before = names@; }
                if part {
                    names.push(self.carried(input, name));
                }
                proof! {
                    assert(fields@[input as int].has(under@) <==> has_whole_left(of_parts, input as int, under@));
                    assert(columns@.take(c + 1) =~= columns@.take(c as int).push(columns@[c as int]));
                    lemma_among_more(*self, of_parts, input as int, columns@.take(c as int), columns@[c as int]);
                    if part {
                        assert(names@.take(before.len() as int) =~= before);
                        lemma_listed_push(before, names@);
                    }
                }
                c += 1;
            }
            proof! {
                assert(columns@.take(c as int) =~= columns@);
                lemma_below_more(*self, of_parts, input as int, columns@);
            }
            input += 1;
        }
        let mut input = 0;
        proof_decl! { let ghost parted = names@; }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                *self == *old(self),
                input <= self.inputs@.len(),
                fields@.len() == self.inputs@.len(),
                forall|i: int, w: Text| 0 <= i < fields@.len() ==> (#[trigger] fields@[i].has(w)
                    <==> has_whole_left(of_parts, i, w)),
                forall|name: Text| #[trigger] is_listed(names@, name) <==> is_listed(parted, name)
                    || whole_below(*self, of_parts, input as int, name),
            decreases self.inputs@.len() - input,
        ))]
        while input < self.inputs.len() {
            let wholes = fields[input].listed();
            let mut w = 0;
            proof_decl! { let ghost had = names@; }
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    *self == *old(self),
                    input < self.inputs@.len(),
                    w <= wholes@.len(),
                    forall|name: Text| #[trigger] is_listed(names@, name) <==> is_listed(had, name)
                        || exists|m: int| 0 <= m < w && name == carried_name(*self, input as int, (#[trigger] wholes@[m])@),
                decreases wholes@.len() - w,
            ))]
            while w < wholes.len() {
                proof_decl! { let ghost before = names@; }
                names.push(self.carried(input, wholes[w].as_str()));
                proof! {
                    assert(names@.take(before.len() as int) =~= before);
                    lemma_listed_push(before, names@);
                }
                w += 1;
            }
            proof! {
                assert forall|name: Text| #[trigger] is_listed(names@, name) <==> is_listed(parted, name)
                    || whole_below(*self, of_parts, input + 1, name) by {
                    lemma_whole_more(*self, of_parts, input as int, fields@[input as int], wholes@, name);
                }
            }
            input += 1;
        }
        let (input, kept) = self.mandatory();
        let mut gone: Vec<String> = Vec::new();
        let mut g = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                *self == *old(self),
                g <= kept@.len(),
                kept@.len() > 0 ==> input < self.inputs@.len(),
                gone@.len() == g,
                forall|m: int| 0 <= m < g ==> (#[trigger] gone@[m])@ == carried_name(*self, input as int, kept@[m]@),
            decreases kept@.len() - g,
        ))]
        while g < kept.len() {
            gone.push(self.carried(input, kept[g]));
            g += 1;
        }
        proof! {
            lemma_mandatory_names(*self, input as int, kept@, gone@);
        }
        let mut out: Vec<String> = Vec::new();
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= names@.len(),
                forall|name: Text| #[trigger] is_listed(gone@, name) <==> is_mandatory_name(*old(self), name),
                forall|name: Text| #[trigger] is_listed(out@, name) <==> is_listed(names@.take(i as int), name)
                    && !is_mandatory_name(*old(self), name),
            decreases names@.len() - i,
        ))]
        while i < names.len() {
            let there = has_name(gone.as_slice(), names[i].as_str());
            proof_decl! { let ghost before = out@; }
            if !there {
                out.push(names[i].clone());
                proof! {
                    assert(out@.take(before.len() as int) =~= before);
                    lemma_listed_push(before, out@);
                }
            }
            proof! {
                assert(there == is_listed(gone@, names@[i as int]@));
                assert(names@.take(i + 1) =~= names@.take(i as int).push(names@[i as int]));
                assert(names@.take(i + 1).take(i as int) =~= names@.take(i as int));
                lemma_listed_push(names@.take(i as int), names@.take(i + 1));
            }
            i += 1;
        }
        proof! {
            assert(names@.take(i as int) =~= names@);
            assert(all_left(*old(self), of@, of_parts));
            assert forall|name: Text| #[trigger] is_listed(names@, name) <==> names_left(*old(self), of_parts, name) by {
                assert(is_listed(parted, name) <==> has_name_left(of_parts, name)
                    || part_below(*self, of_parts, self.inputs@.len() as int, name));
            }
        }
        out
    }

    /// Whether `select` has a column twice: one it writes twice, or one path of
    /// two events, which would have one name.
    #[verus_verify]
    #[cfg_attr(verus_keep_ghost, verifier::loop_isolation(false))]
    #[verus_spec(r =>
        ensures
            *final(self) == *old(self),
            !r ==> named_apart(*old(self), of@),
    )]
    pub(super) fn selects_twice(&mut self, of: &[Part], grouped: bool) -> bool {
        let mut columns: Vec<String> = Vec::new();
        let mut owners: Vec<(String, Option<&str>)> = Vec::new();
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= of@.len(),
                *self == *old(self),
                columns@.len() == i,
                forall|k: int| 0 <= k < i ==> names_column(*old(self), of@[k], (#[trigger] columns@[k])@),
                forall|k: int, m: int| 0 <= k < m < i ==> (#[trigger] columns@[k])@ != (#[trigger] columns@[m])@,
            decreases of@.len() - i,
        ))]
        while i < of.len() {
            let e = &of[i];
            let written = self.column_name(e);
            let path = if grouped { None } else { self.container(e) };
            let shown = match path {
                Some((_, path)) => fields::written(&path.steps),
                None => written.clone(),
            };
            // What is no field, such as an outcome variable, is of no event.
            let owner = match &e.is {
                Kind::Field(path) => Some(path.of.as_str()),
                _ => None,
            };
            if has_name(&columns, written.as_str()) || another_owns(&mut owners, shown, owner) {
                return true;
            }
            proof_decl! { let ghost had = columns@; }
            columns.push(written);
            proof! {
                assert forall|k: int| 0 <= k < i + 1 implies names_column(*old(self), of@[k], (#[trigger] columns@[k])@) by {
                    if k < i {
                        assert(columns@[k] == had[k]);
                    }
                }
                assert forall|k: int, m: int| 0 <= k < m < i + 1 implies (#[trigger] columns@[k])@ != (#[trigger] columns@[m])@ by {
                    assert(columns@[k] == had[k]);
                    if m < i {
                        assert(columns@[m] == had[m]);
                    }
                }
            }
            i += 1;
        }
        proof! {
            let views = columns@.map_values(|n: String| n@);
            assert(views.no_duplicates()) by {
                assert forall|k: int, m: int| 0 <= k < views.len() && 0 <= m < views.len() && k != m implies views[k] != views[m] by {
                    if k < m {
                        assert(columns@[k]@ != columns@[m]@);
                    } else {
                        assert(columns@[m]@ != columns@[k]@);
                    }
                }
            }
            assert forall|k: int| 0 <= k < of@.len() implies names_column(*old(self), of@[k], #[trigger] views[k]) by {
                assert(views[k] == columns@[k]@);
            }
        }
        false
    }

    /// The options that a module says something of.
    #[verus_verify]
    #[verus_spec(
        ensures
            final(self).inputs == old(self).inputs,
            ({
                let unknown = unknown_options(parts.options@);
                let held = option_said(parts.options@, "suppression_window"@) is Some;
                let n = old(steps)@.len();
                &&& final(steps)@.len() == n + unknown + if held { 1int } else { 0int }
                &&& final(steps)@.take(n as int) == old(steps)@
                &&& forall|k: int| n <= k < n + unknown ==> (#[trigger] final(steps)@[k]).0 is Option
                &&& held ==> final(steps)@.last().0 is Suppression
            }),
    )]
    fn options(&mut self, parts: &Query, steps: &mut Vec<(After, ByteSpan)>) {
        // One the page does not have may do anything.
        let mut i = 0;
        proof! { assert(parts.options@.take(0) =~= Seq::empty()); }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= parts.options@.len(),
                self.inputs == old(self).inputs,
                steps@.len() == old(steps)@.len() + unknown_options(parts.options@.take(i as int)),
                old(steps)@.len() <= steps@.len(),
                steps@.take(old(steps)@.len() as int) == old(steps)@,
                forall|k: int| old(steps)@.len() <= k < steps@.len() ==> (#[trigger] steps@[k]).0 is Option,
            decreases parts.options@.len() - i,
        ))]
        while i < parts.options.len() {
            let option = &parts.options[i];
            proof! {
                assert(parts.options@.take(i + 1).drop_last() =~= parts.options@.take(i as int));
                assert(parts.options@.take(i + 1).last() == *option);
            }
            i += 1;
            if option.name.as_str() == "allow_zero_values"
                || option.name.as_str() == "suppression_window"
            {
                continue;
            }
            self.session.stage(option.at);
            let at = self.session.place(option.at);
            let text = self.session.written(option.at);
            let args = vec![Argument::Of(Term::text(text).at(at, &[]))];
            let of = Boxed::new("options", Why::Unresolved, args);
            proof_decl! { let ghost before = steps@; }
            steps.push((After::Option(of), at));
            proof! { assert(steps@.take(old(steps)@.len() as int) =~= before.take(old(steps)@.len() as int)); }
        }
        proof! { assert(parts.options@.take(i as int) =~= parts.options@); }
        if let Some((at, value)) = self.option(parts, "suppression_window") {
            self.session.stage(*at);
            let at = self.session.place(*at);
            let of = Boxed::new(
                "options.suppression_window",
                Why::Unsupported,
                vec![Argument::Of(Term::text(value).at(at, &[]))],
            );
            proof_decl! { let ghost before = steps@; }
            steps.push((After::Suppression(of), at));
            proof! { assert(steps@.take(old(steps)@.len() as int) =~= before.take(old(steps)@.len() as int)); }
        }
    }

    /// The input and the path of the whole map or repeated field that a field
    /// of an event or an entity reads a part of, or nothing where it reads none.
    #[verus_verify]
    #[verus_spec(r =>
        ensures
            *final(self) == *old(self),
            !(e.is is Field || e.is is Column) ==> r is None,
            contained(*old(self), *e, r is Some),
            r matches Some((input, whole)) ==> input < old(self).inputs@.len() && !(
            old(self).inputs@[input as int].source is Stage
                || old(self).inputs@[input as int].source is Table) && exists|typed: Seq<Step>|
                #![trigger all_said(typed)]
                is_whole_of(old(self).inputs@[input as int].source, typed, whole) && reads_part(
                    typed,
                    whole,
                ) && (e.is matches Kind::Field(path) ==> located(*old(self), path) == Some(
                    (input as int, all_said(typed)),
                )),
    )]
    fn container(&mut self, e: &Part) -> Option<(usize, fields::Path)> {
        // `locate` finds nothing for any other part.
        if !matches!(e.is, Kind::Field(_) | Kind::Column(..)) {
            return None;
        }
        let (input, path) = self.locate(e)?;
        let source = &self.inputs.get(input)?.source;
        // A column of a stage or a table is no list, whatever an event has by
        // that name.
        if matches!(source, Source::Stage(_) | Source::Table(_)) {
            return None;
        }
        let mut names: Vec<Raw> = Vec::new();
        let mut i = 0;
        proof! { assert(path.steps@.skip(0) =~= path.steps@); }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= path.steps@.len(),
                names_raw(names@, names_before_key(path.steps@.take(i as int))),
                forall|k: int| 0 <= k < i ==> (#[trigger] path.steps@[k] is Field || path.steps@[k] is Index),
                names_before_key(path.steps@) == names_before_key(path.steps@.take(i as int))
                    + names_before_key(path.steps@.skip(i as int)),
            invariant_except_break
                true,
            ensures
                names_raw(names@, names_before_key(path.steps@)),
            decreases path.steps@.len() - i,
        ))]
        while i < path.steps.len() {
            proof! {
                assert(path.steps@.skip(i as int)[0] == path.steps@[i as int]);
                assert(path.steps@.skip(i as int).skip(1) =~= path.steps@.skip(i + 1));
            }
            if matches!(path.steps[i], Step::Label(_) | Step::Key(_)) {
                proof! {
                    assert(names_before_key(path.steps@.skip(i as int)) =~= Seq::<Text>::empty());
                    assert(names_before_key(path.steps@) =~= names_before_key(path.steps@.take(i as int)));
                }
                break;
            }
            proof! {
                assert forall|k: int| 0 <= k < i implies (#[trigger] path.steps@.take(i as int)[k] is Field
                    || path.steps@.take(i as int)[k] is Index) by {
                    assert(path.steps@.take(i as int)[k] == path.steps@[k]);
                }
                lemma_names_push(path.steps@.take(i as int), path.steps@[i as int]);
                assert(path.steps@.take(i as int).push(path.steps@[i as int]) =~= path.steps@.take(i + 1));
            }
            if let Step::Field { name, .. } = &path.steps[i] {
                names.push(Raw::Name(name.clone()));
            }
            i += 1;
            proof! {
                if i == path.steps@.len() {
                    assert(path.steps@.take(i as int) =~= path.steps@);
                }
                assert(names_before_key(path.steps@) =~= names_before_key(path.steps@.take(i as int))
                    + names_before_key(path.steps@.skip(i as int)));
            }
        }
        proof! {
            if path.steps@.len() == 0 {
                assert(path.steps@.take(0) =~= path.steps@);
            }
        }
        let root = match source {
            Source::Graph => fields::Root::Entity,
            Source::Detections => fields::Root::Detection,
            _ => fields::Root::Event,
        };
        let whole = fields::walk(root, names.as_slice());
        let part = whole.steps.len() != path.steps.len() || whole.repeats();
        proof! {
            assert(is_whole_of(*source, path.steps@, whole));
            assert(part == reads_part(path.steps@, whole));
        }
        if part { Some((input, whole)) } else { None }
    }

    /// `%table.write_row(column: value)`: the rows, with the values beside them
    /// under the table's names while they are sent.
    #[verus_verify]
    #[verus_spec(r =>
        ensures
            r is Export || r is Write,
            (statement.says matches Says::Part(Part { at, is: Kind::Write(call) }) && at
                == statement.at && fold(Case::Ascii, call.function@) == "write_row"@) ==> r is Write,
            r is Write ==> (statement.says matches Says::Part(Part { at, is: Kind::Write(call) })
                && fold(Case::Ascii, call.function@) == "write_row"@),
            r matches After::Write(table, set, joined) ==> (statement.says matches Says::Part(
                Part { at, is: Kind::Write(call) },
            ) && at == statement.at && table@ == call.table@ && joined@.len() == 0
                && set@.len() == valued(call.args@).len() && forall|k: int|
                0 <= k < set@.len() && (#[trigger] valued(call.args@)[k]).name is Some ==> set@[k].0@
                    == seq!['%'] + call.table@ + seq!['.'] + valued(call.args@)[k].name->0@),
    )]
    fn exported(&mut self, statement: &Line, ctx: Ctx) -> After {
        // A call in parentheses is no write.
        let call = match &statement.says {
            Says::Part(Part {
                at,
                is: Kind::Write(call),
            }) if at.start == statement.at.start && at.end == statement.at.end => Some(call),
            _ => None,
        };
        let writes = match call {
            Some(call) => is_write_row(call.function.as_str()),
            None => false,
        };
        let (Some(call), true) = (call, writes) else {
            let at = self.session.place(statement.at);
            let text = self.session.written(statement.at);
            let args = vec![Argument::Of(Term::text(text).at(at, &[]))];
            return After::Export(Boxed::new("export", Why::Unsupported, args));
        };
        let table = &call.table;
        let mut set: Vec<(String, Term)> = Vec::new();
        let mut i = 0;
        proof! { assert(call.args@.take(0) =~= Seq::empty()); }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= call.args@.len(),
                set@.len() == valued(call.args@.take(i as int)).len(),
                forall|k: int|
                    0 <= k < set@.len() && (#[trigger] valued(call.args@.take(i as int))[k]).name is Some
                        ==> set@[k].0@ == seq!['%'] + table@ + seq!['.'] + valued(
                        call.args@.take(i as int),
                    )[k].name->0@,
            decreases call.args@.len() - i,
        ))]
        while i < call.args.len() {
            let argument = &call.args[i];
            proof! {
                assert(call.args@.take(i + 1).drop_last() =~= call.args@.take(i as int));
                assert(call.args@.take(i + 1).last() == *argument);
            }
            i += 1;
            let Some(value) = argument.value.as_ref() else {
                continue;
            };
            let name = match &argument.name {
                Some(name) => name.clone(),
                None => self.column_name(value),
            };
            proof! { reveal_strlit("%"); reveal_strlit("."); }
            let mut column = String::from_str("%");
            column.push_str(table.as_str());
            column.push('.');
            column.push_str(name.as_str());
            set.push((column, self.value(value, ctx, 0)));
        }
        proof! { assert(call.args@.take(i as int) =~= call.args@); }
        After::Write(table.clone(), set, Vec::new())
    }
}

#[verus_verify]
impl Lowering<'_, '_> {
    /// `dedup`: one row of each key, for each section of it.
    #[verus_spec(
        ensures
            final(steps)@.len() >= old(steps)@.len(),
            final(steps)@.take(old(steps)@.len() as int) == old(steps)@,
            forall|k: int| old(steps)@.len() <= k < final(steps)@.len() ==> (#[trigger] final(steps)@[k]).0 is Keep,
            proved_in(*old(self)) && parts.dedup@.len() == 1 && parts.dedup@[0].of@.len() > 0
                && list_covered(parts.dedup@[0].of@) && no_repeated_key(*old(self), ctx, parts.dedup@[0].of@) ==> {
                &&& grows(*old(self), *final(self))
                &&& final(steps)@.len() == old(steps)@.len() + 1
                &&& final(steps)@.take(old(steps)@.len() as int) == old(steps)@
                &&& dedup_step(
                    *old(self),
                    *final(self),
                    ctx,
                    parts.dedup@[0].of@,
                    final(steps)@.last().0,
                )
            },
    )]
    fn deduped(&mut self, parts: &Query, ctx: Ctx, steps: &mut Vec<(After, ByteSpan)>) {
        let mut n = 0;
        proof_decl! {
            let ghost first = *self;
            let ghost was = steps@;
            let ghost proved = proved_in(*self) && parts.dedup@.len() == 1
                && parts.dedup@[0].of@.len() > 0 && list_covered(parts.dedup@[0].of@)
                && no_repeated_key(*self, ctx, parts.dedup@[0].of@);
        }
        proof! { assert(steps@.take(was.len() as int) =~= was); }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                n <= parts.dedup@.len(),
                steps@.len() >= was.len(),
                steps@.take(was.len() as int) == was,
                forall|k: int| was.len() <= k < steps@.len() ==> (#[trigger] steps@[k]).0 is Keep,
                proved == (proved_in(first) && parts.dedup@.len() == 1
                    && parts.dedup@[0].of@.len() > 0 && list_covered(parts.dedup@[0].of@)
                    && no_repeated_key(first, ctx, parts.dedup@[0].of@)),
                proved && n == 0 ==> *self == first && steps@ == was,
                proved && n == 1 ==> grows(first, *self) && steps@.len() == was.len() + 1
                    && steps@.take(was.len() as int) == was
                    && dedup_step(first, *self, ctx, parts.dedup@[0].of@, steps@.last().0),
            decreases parts.dedup@.len() - n,
        ))]
        while n < parts.dedup.len() {
            let section = &parts.dedup[n];
            n += 1;
            let place = self.session.place(section.at);
            let per = self.keys_of(&section.of, ctx, place);
            if per.is_empty() {
                continue;
            }
            proof_decl! { let ghost (before, terms) = (*self, per@); }
            self.session.stage(section.at);
            let per = Keys::by(per, MissingKey::Same);
            proof_decl! { let ghost had = steps@; }
            steps.push((After::Keep(1, per, Order(Vec::new())), place));
            proof! {
                assert(steps@.take(was.len() as int) =~= had.take(was.len() as int));
            }
            proof! {
                if proved {
                    lemma_grows_aside(before, *self);
                    lemma_worth_on(first, before, *self, ctx, terms, section.of@, true);
                    assert(steps@.take(was.len() as int) =~= was);
                }
            }
        }
    }

    /// The keys that a section of `dedup` lists. "Any non-repeated, non-array, and
    /// non-grouped event fields" (deduplication): of a repeated one it is a box.
    #[verus_spec(r =>
        ensures
            proved_in(*old(self)) && list_covered(of@) && no_repeated_key(*old(self), ctx, of@) ==> grows(*old(self), *final(self))
                && terms_worth(*old(self), *final(self), ctx, r@, of@, true),
    )]
    fn keys_of(&mut self, of: &[Part], ctx: Ctx, place: ByteSpan) -> Vec<Term> {
        let mut per: Vec<Term> = Vec::with_capacity(of.len());
        // Which are lists, before any of them is read.
        let lists = self.repeated_keys(of, ctx);
        let mut i = 0;
        proof_decl! {
            let ghost first = *self;
            let ghost proved = proved_in(*self) && list_covered(of@) && no_repeated_key(*self, ctx, of@);
        }
        proof! { lemma_grows_aside(first, *self); }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= of@.len(),
                lists@.len() == of@.len(),
                forall|k: int| 0 <= k < of@.len() && #[trigger] lists@[k] ==> repeated_key(first, ctx, of@[k]),
                proved == (proved_in(first) && list_covered(of@) && no_repeated_key(first, ctx, of@)),
                proved ==> grows(first, *self) && proved_in(*self)
                    && terms_worth(first, *self, ctx, per@, of@.take(i as int), true),
            decreases of@.len() - i,
        ))]
        while i < of.len() {
            let e = &of[i];
            if lists[i] {
                proof! { assert(repeated_key(first, ctx, of@[i as int])); }
                let boxed = self.boxed_deep(e, ctx);
                per.push(boxed);
                i += 1;
                continue;
            }
            proof_decl! { let ghost (was, terms) = (*self, per@); }
            let typed = self.typed(e);
            let term = self.value(e, ctx, 0);
            proof_decl! { let ghost bare = term; }
            let key = self.search_key(term, typed, place);
            proof_decl! { let ghost made = key; }
            per.push(key);
            proof! {
                if proved {
                    assert(covered(of@[i as int], 0));
                    assert(gives_value(was, *self, bare, *e, ctx, 0));
                    lemma_one_more(first, was, *self, ctx, terms, of@.take(i as int), bare, made, *e, true);
                    assert(per@ =~= terms.push(made));
                    assert(of@.take(i as int).push(*e) =~= of@.take(i + 1));
                }
            }
            i += 1;
        }
        proof! { assert(of@.take(of@.len() as int) =~= of@); }
        per
    }

    /// Which of the parts are repeated fields of an event.
    #[verus_spec(r =>
        ensures
            *final(self) == *old(self),
            r@.len() == of@.len(),
            forall|k: int| 0 <= k < of@.len() && #[trigger] r@[k] ==> repeated_key(*old(self), ctx, of@[k]),
    )]
    fn repeated_keys(&mut self, of: &[Part], ctx: Ctx) -> Vec<bool> {
        let mut r = Vec::with_capacity(of.len());
        proof_decl! { let ghost first = *self; }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                *self == first,
                r@.len() <= of@.len(),
                forall|k: int| 0 <= k < r@.len() && #[trigger] r@[k] ==> repeated_key(first, ctx, of@[k]),
            decreases of@.len() - r@.len(),
        ))]
        while r.len() < of.len() {
            let e = &of[r.len()];
            let mut list = false;
            let of_event = !matches!(ctx, Ctx::Grouped) && matches!(e.is, Kind::Field(_));
            let found = if of_event { self.locate(e) } else { None };
            if let Some((_, path)) = found {
                list = path.repeats();
                proof! {
                    if list {
                        let k = choose|k: int|
                            0 <= k < path.steps@.len() && ((#[trigger] path.steps@[k]) matches Step::Field { repeated, .. }
                                && repeated);
                        assert(all_said(path.steps@)[k] == said(path.steps@[k]));
                    }
                }
            }
            r.push(list);
        }
        r
    }

    /// `order` and `limit`. Gives the order that a `limit` cuts, or none.
    #[verus_spec(r =>
        ensures
            proved_in(*old(self)) && order_covered(*parts) && parts.limit@.len() > 0 ==> {
                &&& grows(*old(self), *final(self))
                &&& is_the_order(*old(self), *final(self), ctx, r, sorts(*parts))
                &&& limits_steps(
                    *old(self),
                    *final(self),
                    ctx,
                    *parts,
                    old(steps)@,
                    final(steps)@,
                    parts.limit@.len() as int,
                )
            },
            parts.limit@.len() == 0 ==> r.0@.len() == 0 && final(steps)@ == old(steps)@,
            final(steps)@.len() == old(steps)@.len() + parts.limit@.len(),
            final(steps)@.take(old(steps)@.len() as int) == old(steps)@,
            forall|k: int| old(steps)@.len() <= k < final(steps)@.len() ==> (#[trigger] final(steps)@[k]).0 is Keep,
    )]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(clippy::too_many_lines, reason = "most of it is the proof")
    )]
    fn sorted(&mut self, parts: &Query, ctx: Ctx, steps: &mut Vec<(After, ByteSpan)>) -> Order {
        // Nothing is read for a sort that is left out: a repeated field read here is a row
        // for each of its values.
        if parts.limit.is_empty() {
            proof! { assert(steps@.take(steps@.len() as int) =~= steps@); }
            if !parts.limit_unsaid {
                self.unsorted(parts);
            }
            return Order(Vec::new());
        }
        let mut order = Order(Vec::new());
        let mut cut = Order(Vec::new());
        let mut n = 0;
        proof_decl! {
            let ghost first = *self;
            let ghost was = steps@;
            let ghost proved = proved_in(*self) && order_covered(*parts);
        }
        proof! {
            lemma_grows_aside(first, *self);
            if parts.order@.len() > 0 {
                lemma_sorts_to(*parts, 0);
            } else {
                assert(sorts_to(*parts, 0) =~= Seq::<(Part, bool)>::empty());
                assert(sorts(*parts) =~= Seq::<(Part, bool)>::empty());
            }
            assert(order_terms(order) =~= Seq::<Term>::empty());
            assert(order_terms(cut) =~= Seq::<Term>::empty());
            assert(sorted_parts(sorts_to(*parts, 0)) =~= Seq::<Part>::empty());
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                n <= parts.order@.len(),
                steps@ == was,
                proved == (proved_in(first) && order_covered(*parts)),
                n == parts.order@.len() ==> sorts_to(*parts, n as int) == sorts(*parts),
                proved ==> grows(first, *self) && proved_in(*self)
                    && is_the_order(first, *self, ctx, order, sorts_to(*parts, n as int))
                    && is_the_order(first, *self, ctx, cut, sorts_to(*parts, n as int)),
            decreases parts.order@.len() - n,
        ))]
        while n < parts.order.len() {
            let section = &parts.order[n];
            let mut i = 0;
            proof! {
                lemma_sorts_to(*parts, n as int);
                assert(sorts_to(*parts, n as int) + section.by@.take(0) =~= sorts_to(*parts, n as int));
            }
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    n < parts.order@.len(),
                    *section == parts.order@[n as int],
                    i <= section.by@.len(),
                    steps@ == was,
                    proved == (proved_in(first) && order_covered(*parts)),
                    proved ==> grows(first, *self) && proved_in(*self)
                        && is_the_order(first, *self, ctx, order, sorts_to(*parts, n as int) + section.by@.take(i as int))
                        && is_the_order(first, *self, ctx, cut, sorts_to(*parts, n as int) + section.by@.take(i as int)),
                decreases section.by@.len() - i,
            ))]
            while i < section.by.len() {
                let (value, down) = &section.by[i];
                proof_decl! { let ghost (before, o, c) = (*self, order, cut); }
                let term = self.value(value, ctx, 0);
                proof_decl! { let ghost made = term; }
                let dir = if *down { Dir::Desc } else { Dir::Asc };
                cut.0
                    .push((term.again(), Choice::of(dir), self.missing_place(*down)));
                order
                    .0
                    .push((term, Choice::of(dir), self.missing_place(*down)));
                proof! {
                    if proved {
                        let one = section.by@[i as int];
                        let by = sorts_to(*parts, n as int) + section.by@.take(i as int);
                        assert(covered(parts.order@[n as int].by@[i as int].0, 0));
                        assert(gives_value(before, *self, made, one.0, ctx, 0));
                        let (x, y) = (order.0@.last(), cut.0@.last());
                        lemma_one_key_more(first, before, *self, ctx, o, order, by, one, made, x.1, x.2);
                        lemma_one_key_more(first, before, *self, ctx, c, cut, by, one, made, y.1, y.2);
                        assert(by.push(one) =~= sorts_to(*parts, n as int) + section.by@.take(i + 1));
                    }
                }
                i += 1;
            }
            proof! { assert(section.by@.take(section.by@.len() as int) =~= section.by@); }
            n += 1;
            proof! {
                if n == parts.order@.len() {
                    lemma_sorts_to(*parts, n - 1);
                }
            }
        }
        let mut n = 0;
        let mut sort = order;
        proof! { assert(steps@.take(was.len() as int) =~= was); }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                n <= parts.limit@.len(),
                steps@.len() == was.len() + n,
                steps@.take(was.len() as int) == was,
                forall|k: int| was.len() <= k < steps@.len() ==> (#[trigger] steps@[k]).0 is Keep,
                proved == (proved_in(first) && order_covered(*parts)),
                proved ==> grows(first, *self)
                    && is_the_order(first, *self, ctx, cut, sorts(*parts))
                    && limits_steps(first, *self, ctx, *parts, was, steps@, n as int)
                    && if n == 0 {
                        is_the_order(first, *self, ctx, sort, sorts(*parts))
                    } else {
                        sort.0@.len() == 0
                    },
            decreases parts.limit@.len() - n,
        ))]
        while n < parts.limit.len() {
            let section = &parts.limit[n];
            proof_decl! { let ghost (before, steps_before, given) = (*self, steps@, sort); }
            // More rows than a module can say is all of them.
            self.session.stage(section.at);
            let place = self.session.place(section.at);
            steps.push((After::Keep(section.most, Keys::None, sort), place));
            sort = Order(Vec::new());
            proof! { assert(steps@.take(was.len() as int) =~= steps_before.take(was.len() as int)); }
            proof! {
                if proved {
                    lemma_grows_aside(before, *self);
                    lemma_limits_on(first, before, *self, ctx, *parts, was, steps_before, n as int);
                    lemma_worth_on(first, before, *self, ctx, order_terms(cut), sorted_parts(sorts(*parts)), false);
                    if n == 0 {
                        lemma_worth_on(first, before, *self, ctx, order_terms(given), sorted_parts(sorts(*parts)), false);
                    }
                    assert(steps@.take(was.len() as int) =~= steps_before.take(was.len() as int));
                    assert forall|k: int| 0 <= k < n implies #[trigger] steps@[was.len() + k]
                        == steps_before[was.len() + k] by {}
                }
            }
            n += 1;
        }
        cut
    }

    /// Where a value that is missing stands in a key of `order`: last where the greatest
    /// comes first. In an ascending order no page says it (open `missing_order`): first, as
    /// GoogleSQL has it, or last.
    #[verus_spec(r =>
        ensures
            is_missing_place(self.profile.says().language, r.formal(), down),
    )]
    fn missing_place(&self, down: bool) -> Choice<Place> {
        if down {
            return Choice::of(Place::Last);
        }
        let why = self.profile.unknown("missing_order");
        let r = Choice::open(&why, Place::First, Place::Last);
        proof! { assert(first_or_last(why) == r.formal()); }
        r
    }

    /// `select` and `unselect`.
    #[verus_spec(
        ensures
            shown_steps(
                old(self).staged,
                *parts,
                final(steps)@.skip(old(steps)@.len() as int),
            ),
            final(steps)@.len() >= old(steps)@.len(),
            final(steps)@.take(old(steps)@.len() as int) == old(steps)@,
            proved_in(*old(self)) && !old(self).staged && ctx is Grouped && one_list(*parts) ==> {
                &&& grows(*old(self), *final(self))
                &&& final(steps)@.len() == old(steps)@.len() + 1
                &&& final(steps)@.take(old(steps)@.len() as int) == old(steps)@
                &&& shows_step(*old(self), *final(self), ctx, *parts, final(steps)@.last().0)
            },
    )]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(clippy::too_many_lines, reason = "one walk, with its proof")
    )]
    fn columns(&mut self, parts: &Query, ctx: Ctx, steps: &mut Vec<(After, ByteSpan)>) {
        proof_decl! {
            let ghost first = *self;
            let ghost was = steps@;
            let ghost proved = proved_in(*self) && !self.staged && ctx is Grouped && one_list(*parts);
        }
        self.staged_lists(&parts.select);
        self.staged_lists(&parts.unselect);
        if self.staged {
            proof! {
                assert(steps@.take(was.len() as int) =~= was);
                assert(steps@.skip(was.len() as int) =~= Seq::empty());
            }
            return;
        }
        proof_decl! { let ghost told = *self; }
        proof! { lemma_grows_aside(first, *self); }
        let mut i = 0;
        proof! { assert(steps@.take(was.len() as int) =~= was); }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= parts.select@.len(),
                steps@.len() == was.len() + i,
                steps@.take(was.len() as int) == was,
                forall|k: int| was.len() <= k < steps@.len() ==> (#[trigger] steps@[k]).0 is Select,
                told == (Lowering { session: told.session, ..first }),
                grows(first, told),
                proved == (proved_in(first) && !first.staged && ctx is Grouped && one_list(*parts)),
                proved && i == 0 ==> *self == told && steps@ == was,
                proved && i == 1 ==> grows(first, *self) && steps@.len() == was.len() + 1
                    && steps@.take(was.len() as int) == was
                    && shows_step(first, *self, ctx, *parts, steps@.last().0),
            decreases parts.select@.len() - i,
        ))]
        while i < parts.select.len() {
            let section = &parts.select[i];
            proof_decl! { let ghost before = *self; }
            #[cfg_attr(verus_keep_ghost, allow(unused_mut))]
            let mut set = self.set_of(&section.of, ctx);
            if matches!(ctx, Ctx::Above) {
                self.keep_mandatory(&mut set, section.at);
            }
            proof! {
                if proved {
                    lemma_grows_on(first, before, *self);
                    if set@.len() == section.of@.len() {
                        lemma_set_from(first, before, *self, ctx, set@, section.of@);
                    }
                }
            }
            proof_decl! { let ghost had = steps@; }
            steps.push((After::Select(set), self.session.place(section.at)));
            proof! { assert(steps@.take(was.len() as int) =~= had.take(was.len() as int)); }
            proof! {
                if proved {
                    assert(steps@.take(was.len() as int) =~= was);
                }
            }
            i += 1;
        }
        let mut n = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                n <= parts.unselect@.len(),
                steps@.len() == was.len() + parts.select@.len() + n,
                steps@.take(was.len() as int) == was,
                forall|k: int| was.len() <= k < steps@.len() ==> if k < was.len() + parts.select@.len() {
                    (#[trigger] steps@[k]).0 is Select
                } else {
                    steps@[k].0 is Unselect
                },
                told == (Lowering { session: told.session, ..first }),
                grows(first, told),
                proved == (proved_in(first) && !first.staged && ctx is Grouped && one_list(*parts)),
                proved && parts.select@.len() == 0 && n == 0 ==> *self == told && steps@ == was,
                proved && (parts.select@.len() == 1 || n == 1) ==> grows(first, *self)
                    && steps@.len() == was.len() + 1 && steps@.take(was.len() as int) == was
                    && shows_step(first, *self, ctx, *parts, steps@.last().0),
            decreases parts.unselect@.len() - n,
        ))]
        while n < parts.unselect.len() {
            let section = &parts.unselect[n];
            let names = self.left_out(&section.of, ctx);
            proof_decl! { let ghost had = steps@; }
            steps.push((After::Unselect(names), self.session.place(section.at)));
            proof! { assert(steps@.take(was.len() as int) =~= had.take(was.len() as int)); }
            proof! {
                if proved {
                    assert(steps@.take(was.len() as int) =~= was);
                }
            }
            n += 1;
        }
        proof! {
            let added = steps@.skip(was.len() as int);
            assert forall|k: int| 0 <= k < added.len() implies if k < parts.select@.len() {
                (#[trigger] added[k]).0 is Select
            } else {
                added[k].0 is Unselect
            } by {
                assert(added[k] == steps@[was.len() + k]);
            }
        }
    }

    /// Says of each section that it is a stage's part, and in a stage that it is left out.
    #[verus_spec(
        ensures
            *final(self) == (Lowering { session: final(self).session, ..*old(self) }),
            !old(self).staged ==> final(self).session.source() == old(self).session.source()
                && final(self).session.large() == old(self).session.large(),
    )]
    fn staged_lists(&mut self, sections: &[Listed]) {
        let mut i = 0;
        proof_decl! { let ghost first = *self; }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= sections@.len(),
                *self == (Lowering { session: self.session, ..first }),
                !first.staged ==> self.session.source() == first.session.source()
                    && self.session.large() == first.session.large(),
            decreases sections@.len() - i,
        ))]
        while i < sections.len() {
            let at = sections[i].at;
            self.session.stage(at);
            if self.staged {
                self.session.leave_out(
                    at,
                    "what a stage shows changes no row and no variable of it",
                );
            }
            i += 1;
        }
    }

    /// The columns that `unselect` names.
    #[verus_spec(r =>
        ensures
            ctx is Grouped ==> *final(self) == *old(self) && left_listed(*old(self), r@, of@),
    )]
    fn left_out(&mut self, of: &[Part], ctx: Ctx) -> Vec<String> {
        if matches!(ctx, Ctx::Above) {
            return self.left_above(of);
        }
        let mut names: Vec<String> = Vec::new();
        let mut i = 0;
        proof_decl! { let ghost first = *self; }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= of@.len(),
                *self == first,
                (forall|k: int| 0 <= k < i ==> has_column_of(first, #[trigger] of@[k])) ==> {
                    &&& names@.len() == i
                    &&& forall|k: int|
                        0 <= k < i ==> names_column(first, of@[k], (#[trigger] names@[k])@)
                },
            decreases of@.len() - i,
        ))]
        while i < of.len() {
            let e = &of[i];
            proof! { assert(e == of@[i as int]); }
            // A field that no group has is no column of theirs.
            let gone = match &e.is {
                Kind::Field(path) => self.grouped_by(path).is_none(),
                _ => false,
            };
            if !gone {
                names.push(self.column_name(e));
            }
            i += 1;
        }
        names
    }

    /// The columns that a section of `select` lists, with their values: two keys of one map
    /// show the map once.
    #[verus_spec(r =>
        ensures
            r@.len() <= of@.len(),
            proved_in(*old(self)) && list_covered(of@) && names_known(of@, ctx) ==> {
                &&& grows(*old(self), *final(self))
                &&& distinct_columns(*old(self), of@) ==> r@.len() == of@.len()
                &&& r@.len() == of@.len() ==> set_listed(*old(self), *final(self), ctx, r@, of@)
            },
    )]
    fn set_of(&mut self, of: &[Part], ctx: Ctx) -> Vec<(String, Term)> {
        let mut set: Vec<(String, Term)> = Vec::new();
        let mut i = 0;
        proof_decl! {
            let ghost first = *self;
            let ghost proved = proved_in(*self) && list_covered(of@) && names_known(of@, ctx);
        }
        proof! {
            lemma_grows_aside(first, *self);
            assert(terms_of(set@) =~= Seq::<Term>::empty());
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= of@.len(),
                set@.len() <= i,
                proved == (proved_in(first) && list_covered(of@) && names_known(of@, ctx)),
                proved ==> grows(first, *self) && proved_in(*self),
                proved && set@.len() == i ==> set_listed(first, *self, ctx, set@, of@.take(i as int)),
                proved && distinct_columns(first, of@) ==> set@.len() == i && forall|k: int|
                    0 <= k < i ==> names_column(first, of@[k], (#[trigger] set@[k]).0@),
            decreases of@.len() - i,
        ))]
        while i < of.len() {
            let e = &of[i];
            proof_decl! { let ghost (was, before) = (*self, set@); }
            let (name, value) = self.shown(e, ctx);
            let new = !has_column(&set, &name);
            proof_decl! { let ghost (x, term) = (name, value); }
            proof! {
                if proved && distinct_columns(first, of@) {
                    assert(covered(of@[i as int], 0));
                    assert(first.matched == was.matched);
                    assert(names_column(first, of@[i as int], x@));
                    assert forall|k: int| 0 <= k < set@.len() implies (#[trigger] set@[k]).0@
                        != x@ by {
                        assert(names_column(first, of@[k], set@[k].0@));
                    }
                    assert(new);
                }
            }
            if new {
                set.push((name, value));
            }
            proof! {
                if proved {
                    assert(covered(of@[i as int], 0));
                    lemma_set_more(first, was, *self, ctx, before, of@.take(i as int), x, term, *e);
                    assert(of@.take(i as int).push(*e) =~= of@.take(i + 1));
                }
            }
            i += 1;
        }
        proof! { assert(of@.take(of@.len() as int) =~= of@); }
        set
    }

    /// A column that `select` shows, and its value. Of a map and of a repeated field it is
    /// the whole ([`Self::shown_whole`]).
    #[verus_spec(r =>
        ensures
            covered(*e, 0) && (ctx is Grouped || e.is is Variable) ==> gives_value(
                *old(self),
                *final(self),
                r.1,
                *e,
                ctx,
                0,
            ) && names_column(*old(self), *e, r.0@),
    )]
    fn shown(&mut self, e: &Part, ctx: Ctx) -> (String, Term) {
        let whole = if matches!(ctx, Ctx::Above) {
            self.container(e)
        } else {
            None
        };
        if let Some((input, path)) = whole {
            return self.shown_whole(e, input, &path, ctx);
        }
        let name = self.column_name(e);
        (name, self.value(e, ctx, 0))
    }

    /// The whole that `select` shows of a field, and its column.
    ///
    /// Of a map and of a repeated field the page returns the whole, also where
    /// one key or place is written, and what is shown changes no search. So it
    /// is read of the event itself and not of a copy with one element.
    #[verus_spec(r =>
        ensures
            r.0@ == written_as(all_said(path.steps@)),
            final(self).inputs@.len() == old(self).inputs@.len(),
            forall|k: int| 0 <= k < old(self).inputs@.len() && k != input ==> #[trigger] final(self).inputs@[k]
                == old(self).inputs@[k],
            input < old(self).inputs@.len() ==> final(self).inputs@[input as int].sets(
                "$whole."@ + r.0@,
            ) && reads(r.1, read_term(*final(self), input as int, "$whole."@ + r.0@, ctx)),
            input >= old(self).inputs@.len() ==> final(self).inputs == old(self).inputs && forall|
                w: World,
                s: Scope,
            | #[trigger] worth(w, r.1, s, Value::Missing),
    )]
    fn shown_whole(
        &mut self,
        e: &Part,
        input: usize,
        path: &fields::Path,
        ctx: Ctx,
    ) -> (String, Term) {
        let place = self.session.place(e.at);
        let value = if input < self.inputs.len() {
            let one = &mut self.inputs[input];
            if matches!(one.source, Source::Graph) {
                one.table.insert(one_of_reference(path));
            }
            proof_decl! { let ghost asked = *one; }
            let column = one.whole(path, place);
            let made = self.named(input, column.as_str(), ctx);
            let placed = made.again().at(place, &[]);
            proof! { lemma_placed(placed, made, read_term(*self, input as int, column@, ctx)); }
            placed
        } else {
            let made = Term::constant(Constant::Missing);
            let placed = made.again().at(place, &[]);
            proof! {
                assert forall|w: World, s: Scope| #[trigger] worth(w, placed, s, Value::Missing) by {
                    lemma_constant_worth(w, Constant::Missing, made, s);
                    lemma_placed_worth(w, placed, made, s, Value::Missing);
                }
            }
            placed
        };
        (fields::written(path.steps.as_slice()), value)
    }

    /// The column that `select` and `unselect` name.
    #[verus_spec(r =>
        ensures
            names_column(*self, *e, r@),
    )]
    pub(super) fn column_name(&self, e: &Part) -> String {
        match &e.is {
            Kind::Field(path) => match self.grouped_by(path) {
                Some(column) => column.to_owned(),
                None => written_of(path),
            },
            Kind::Variable(name) => name.clone(),
            _ => written_alone(&self.session, e),
        }
    }

    /// Says of each `order` that nothing cuts that it is left out.
    #[verus_verify]
    #[verus_spec(
        ensures
            final(self).inputs == old(self).inputs,
            final(self).session.cuts() == old(self).session.cuts(),
            final(self).session.source() == old(self).session.source(),
            final(self).session.named() == old(self).session.named(),
    )]
    fn unsorted(&mut self, parts: &Query) {
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= parts.order@.len(),
                self.inputs == old(self).inputs,
                self.session.cuts() == old(self).session.cuts(),
                self.session.source() == old(self).session.source(),
                self.session.named() == old(self).session.named(),
            decreases parts.order@.len() - i,
        ))]
        while i < parts.order.len() {
            let section = &parts.order[i];
            self.session.stage(section.at);
            self.session
                .leave_out(section.at, "a sort that nothing cuts changes no row");
            i += 1;
        }
    }
}

/// Adds to `joined` the names of the columns of `set` that `made` has, in order.
#[verus_spec(
    with
        Ghost(l): Ghost<Lowering>,
    requires
        forall|name: Text| #[trigger] is_listed(made@, name) <==> made_by_join(l, name),
    ensures
        texts_of(final(joined)@) == texts_of(old(joined)@) + names_of(set@).filter(
            |name: Text| made_by_join(l, name),
        ),
)]
fn add_made(set: &[(String, Term)], made: &[String], joined: &mut Vec<String>) {
    let mut i = 0;
    proof_decl! { let ghost was = texts_of(joined@); }
    proof_decl! { let ghost p = |name: Text| made_by_join(l, name); }
    proof! {
        reveal(Seq::filter);
        assert(names_of(set@).take(0).filter(p) =~= Seq::<Text>::empty());
        assert(was + Seq::<Text>::empty() =~= was);
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= set@.len(),
            forall|name: Text| #[trigger] is_listed(made@, name) <==> made_by_join(l, name),
            p == (|name: Text| made_by_join(l, name)),
            texts_of(joined@) == was + names_of(set@).take(i as int).filter(p),
        decreases set@.len() - i,
    ))]
    while i < set.len() {
        let name = &set[i].0;
        proof_decl! { let ghost before = joined@; }
        let found = has_name(made, name.as_str());
        proof! {
            reveal(Seq::filter);
            assert(found == is_listed(made@, name@));
            assert(names_of(set@).take(i + 1).drop_last() =~= names_of(set@).take(i as int));
            assert(names_of(set@).take(i + 1).last() == name@);
            if !found {
                assert(names_of(set@).take(i + 1).filter(p) == names_of(set@).take(i as int).filter(p));
            }
        }
        if found {
            joined.push(name.clone());
            proof! {
                assert(texts_of(joined@) =~= texts_of(before).push(name@));
                assert(names_of(set@).take(i + 1).filter(p) == names_of(set@).take(i as int).filter(p).push(name@));
                assert(texts_of(joined@) =~= was + names_of(set@).take(i + 1).filter(p));
            }
        }
        i += 1;
    }
    proof! { assert(names_of(set@).take(i as int) =~= names_of(set@)); }
}

/// A name behind a text that it starts with, or as it is.
#[verus_spec(r =>
    ensures
        r@ == bare(name@, prefix@),
)]
fn bare_name(name: &str, prefix: &str) -> String {
    let (all, before) = (characters(name), characters(prefix));
    let (n, p) = (all.len(), before.len());
    if p > n {
        return name.to_owned();
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= p,
            p <= n,
            all@ == name@,
            before@ == prefix@,
            n == name@.len(),
            p == prefix@.len(),
            forall|k: int| 0 <= k < i ==> name@[k] == #[trigger] prefix@[k],
        decreases p - i,
    ))]
    while i < p {
        if all[i] != before[i] {
            proof! { assert(!prefix@.is_prefix_of(name@)) by {
                if prefix@.is_prefix_of(name@) {
                    assert(name@.subrange(0, p as int)[i as int] == name@[i as int]);
                }
            } }
            return name.to_owned();
        }
        i += 1;
    }
    proof! { assert(prefix@ =~= name@.subrange(0, p as int)); }
    name.substring_char(p, n).to_owned()
}

/// Whether a list has a name.
#[verus_spec(r =>
    ensures
        r == exists|k: int| 0 <= k < names@.len() && (#[trigger] names@[k])@ == name@,
)]
fn has_name(names: &[String], name: &str) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= names@.len(),
            forall|k: int| 0 <= k < i ==> (#[trigger] names@[k])@ != name@,
        decreases names@.len() - i,
    ))]
    while i < names.len() {
        if names[i].as_str() == name {
            return true;
        }
        i += 1;
    }
    false
}

/// Whether a name is shown of another owner than this one already. Where it is of none, it is
/// of this one from now.
#[verus_spec]
fn another_owns<'a>(
    owners: &mut Vec<(String, Option<&'a str>)>,
    shown: String,
    owner: Option<&'a str>,
) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= owners@.len(),
        decreases owners@.len() - i,
    ))]
    while i < owners.len() {
        if owners[i].0.as_str() == shown.as_str() {
            return match (owners[i].1, owner) {
                (Some(had), Some(of)) => had != of,
                (None, None) => false,
                _ => true,
            };
        }
        i += 1;
    }
    owners.push((shown, owner));
    false
}

verus! {

/// Whether the parts have columns of which no two have one name.
pub(super) open spec fn named_apart(l: Lowering, of: Seq<Part>) -> bool {
    exists|columns: Seq<Seq<char>>| #[trigger]
        columns.no_duplicates() && columns.len() == of.len() && forall|k: int|
            0 <= k < of.len() ==> names_column(l, of[k], #[trigger] columns[k])
}

/// What one part of `unselect` of events lists.
#[cfg(verus_keep_ghost)]
pub(super) ghost enum Left {
    /// A whole field of an input, by its written path.
    Whole(int, Text),
    /// A column by its name.
    Name(Text),
    /// No column.
    Nothing,
}

/// Whether this is what a part lists: of a field or a column that an input has, the whole of
/// that input, which of a field is what it reads or the whole that it reads a part of; of
/// another field the column that groups by it, if one does; of any other part its column.
pub(super) open spec fn is_left(l: Lowering, e: Part, left: Left) -> bool {
    match left {
        Left::Whole(input, name) => {
            &&& e.is is Field || e.is is Column
            &&& 0 <= input < l.inputs@.len()
            &&& e.is matches Kind::Field(path) ==> located(l, path) matches Some((at, said)) && at
                == input && (name == written_as(said) || exists|
                typed: Seq<Step>,
                whole: fields::Path,
            |
                #![trigger all_said(typed), reads_part(typed, whole)]
                all_said(typed) == said && is_whole_of(l.inputs@[input].source, typed, whole)
                    && reads_part(typed, whole) && name == written_as(all_said(whole.steps@)))
        },
        Left::Name(name) => match e.is {
            Kind::Field(path) => located(l, path) is None && exists|i: int|
                0 <= i < l.matched@.len() && (#[trigger] l.matched@[i]).of@ == path.of@
                    && l.matched@[i].path@ == written_of_path(path) && l.matched@[i].column@
                    == name,
            _ => names_column(l, e, name),
        },
        Left::Nothing => e.is matches Kind::Field(path) && located(l, path) is None && forall|
            i: int,
        |
            0 <= i < l.matched@.len() ==> (#[trigger] l.matched@[i]).of@ != path.of@
                || l.matched@[i].path@ != written_of_path(path),
    }
}

/// Whether each part lists what is said of it.
pub(super) open spec fn all_left(l: Lowering, of: Seq<Part>, left: Seq<Left>) -> bool {
    left.len() == of.len() && forall|k: int|
        0 <= k < of.len() ==> is_left(l, of[k], #[trigger] left[k])
}

/// Whether a part lists a column by this name.
pub(super) open spec fn has_name_left(left: Seq<Left>, name: Text) -> bool {
    exists|k: int| 0 <= k < left.len() && #[trigger] left[k] == Left::Name(name)
}

/// Whether a part lists this whole of an input.
pub(super) open spec fn has_whole_left(left: Seq<Left>, input: int, path: Text) -> bool {
    exists|k: int| 0 <= k < left.len() && #[trigger] left[k] == Left::Whole(input, path)
}

/// Whether a name is that of a column of one of the first `n` inputs that is a part of a
/// listed whole.
pub(super) open spec fn part_below(l: Lowering, left: Seq<Left>, n: int, name: Text) -> bool {
    exists|i: int, column: Text|
        0 <= i < n && #[trigger] l.inputs@[i].sets(column) && column != placeless(column, false)
            && has_whole_left(left, i, placeless(column, false)) && name == carried_name(
            l,
            i,
            column,
        )
}

/// Whether a name is that of a listed whole of one of the first `n` inputs.
pub(super) open spec fn whole_below(l: Lowering, left: Seq<Left>, n: int, name: Text) -> bool {
    exists|i: int, path: Text|
        0 <= i < n && #[trigger] has_whole_left(left, i, path) && name == carried_name(l, i, path)
}

/// Whether the parts name a column: by its name, as a part of a listed whole, or as one.
pub(super) open spec fn names_left(l: Lowering, left: Seq<Left>, name: Text) -> bool {
    has_name_left(left, name) || part_below(l, left, l.inputs@.len() as int, name) || whole_below(
        l,
        left,
        l.inputs@.len() as int,
        name,
    )
}

/// Whether a name is that of a column which a search returns whatever it lists
/// (`Lowering::mandatory`).
pub(super) open spec fn is_mandatory_name(l: Lowering, name: Text) -> bool {
    exists|n: int| #[trigger]
        only_own(l, n) && (l.inputs@[n].source is Events && name == carried_name(
            l,
            n,
            "metadata.enrichment_state"@,
        ) || l.inputs@[n].source is Graph && (name == carried_name(l, n, "metadata.entity_type"@)
            || name == carried_name(l, n, "metadata.interval.start_time"@)))
}

/// The names of a list with one more.
proof fn lemma_listed_push(was: Seq<String>, is: Seq<String>)
    requires
        is.len() == was.len() + 1,
        is.take(was.len() as int) == was,
    ensures
        forall|name: Text| #[trigger]
            is_listed(is, name) <==> is_listed(was, name) || name == is.last()@,
{
    assert forall|name: Text| #[trigger] is_listed(is, name) implies is_listed(was, name) || name
        == is.last()@ by {
        let k = choose|k: int| 0 <= k < is.len() && (#[trigger] is[k])@ == name;
        if k < was.len() {
            assert(is.take(was.len() as int)[k] == is[k]);
        }
    }
    assert forall|name: Text|
        is_listed(was, name) || name == is.last()@ implies #[trigger] is_listed(is, name) by {
        if is_listed(was, name) {
            let k = choose|k: int| 0 <= k < was.len() && (#[trigger] was[k])@ == name;
            assert(is.take(was.len() as int)[k] == is[k]);
        } else {
            assert(is[is.len() - 1]@ == name);
        }
    }
}

/// What one part more lists.
proof fn lemma_left_more(left: Seq<Left>, more: Left)
    ensures
        forall|name: Text| #[trigger]
            has_name_left(left.push(more), name) <==> has_name_left(left, name) || more
                == Left::Name(name),
        forall|i: int, w: Text| #[trigger]
            has_whole_left(left.push(more), i, w) <==> has_whole_left(left, i, w) || more
                == Left::Whole(i, w),
{
    let all = left.push(more);
    assert(all[left.len() as int] == more);
    assert forall|k: int| 0 <= k < left.len() implies #[trigger] all[k] == left[k] by {}
    assert forall|name: Text| #[trigger]
        has_name_left(all, name) <==> has_name_left(left, name) || more == Left::Name(name) by {
        if has_name_left(all, name) {
            let k = choose|k: int| 0 <= k < all.len() && #[trigger] all[k] == Left::Name(name);
            if k < left.len() {
                assert(left[k] == all[k]);
            }
        }
        if has_name_left(left, name) {
            let k = choose|k: int| 0 <= k < left.len() && #[trigger] left[k] == Left::Name(name);
            assert(all[k] == left[k]);
        }
    }
    assert forall|i: int, w: Text| #[trigger]
        has_whole_left(all, i, w) <==> has_whole_left(left, i, w) || more == Left::Whole(i, w) by {
        if has_whole_left(all, i, w) {
            let k = choose|k: int| 0 <= k < all.len() && #[trigger] all[k] == Left::Whole(i, w);
            if k < left.len() {
                assert(left[k] == all[k]);
            }
        }
        if has_whole_left(left, i, w) {
            let k = choose|k: int| 0 <= k < left.len() && #[trigger] left[k] == Left::Whole(i, w);
            assert(all[k] == left[k]);
        }
    }
}

/// Whether a name is that of one of some columns that is a part of a listed whole.
pub(super) open spec fn part_among(
    l: Lowering,
    left: Seq<Left>,
    input: int,
    columns: Seq<String>,
    name: Text,
) -> bool {
    exists|c: int|
        0 <= c < columns.len() && (#[trigger] columns[c])@ != placeless(columns[c]@, false)
            && has_whole_left(left, input, placeless(columns[c]@, false)) && name == carried_name(
            l,
            input,
            columns[c]@,
        )
}

/// The same of one column more.
proof fn lemma_among_more(
    l: Lowering,
    left: Seq<Left>,
    input: int,
    columns: Seq<String>,
    more: String,
)
    ensures
        forall|name: Text| #[trigger]
            part_among(l, left, input, columns.push(more), name) <==> part_among(
                l,
                left,
                input,
                columns,
                name,
            ) || (more@ != placeless(more@, false) && has_whole_left(
                left,
                input,
                placeless(more@, false),
            ) && name == carried_name(l, input, more@)),
{
    let all = columns.push(more);
    assert(all[columns.len() as int] == more);
    assert forall|c: int| 0 <= c < columns.len() implies #[trigger] all[c] == columns[c] by {}
    assert forall|name: Text| #[trigger]
        part_among(l, left, input, all, name) <==> part_among(l, left, input, columns, name) || (
        more@ != placeless(more@, false) && has_whole_left(left, input, placeless(more@, false))
            && name == carried_name(l, input, more@)) by {
        if part_among(l, left, input, all, name) {
            let c = choose|c: int|
                0 <= c < all.len() && (#[trigger] all[c])@ != placeless(all[c]@, false)
                    && has_whole_left(left, input, placeless(all[c]@, false)) && name
                    == carried_name(l, input, all[c]@);
            if c < columns.len() {
                assert(columns[c] == all[c]);
            }
        }
        if part_among(l, left, input, columns, name) {
            let c = choose|c: int|
                0 <= c < columns.len() && (#[trigger] columns[c])@ != placeless(columns[c]@, false)
                    && has_whole_left(left, input, placeless(columns[c]@, false)) && name
                    == carried_name(l, input, columns[c]@);
            assert(all[c] == columns[c]);
        }
    }
}

/// The same of one input more.
proof fn lemma_below_more(l: Lowering, left: Seq<Left>, input: int, columns: Seq<String>)
    requires
        0 <= input < l.inputs@.len(),
        forall|name: Text| #[trigger] l.inputs@[input].sets(name) <==> is_listed(columns, name),
    ensures
        forall|name: Text| #[trigger]
            part_below(l, left, input + 1, name) <==> part_below(l, left, input, name)
                || part_among(l, left, input, columns, name),
{
    assert forall|name: Text| #[trigger] part_below(l, left, input + 1, name) implies part_below(
        l,
        left,
        input,
        name,
    ) || part_among(l, left, input, columns, name) by {
        let (i, column) = choose|i: int, column: Text|
            0 <= i < input + 1 && #[trigger] l.inputs@[i].sets(column) && column != placeless(
                column,
                false,
            ) && has_whole_left(left, i, placeless(column, false)) && name == carried_name(
                l,
                i,
                column,
            );
        if i < input {
            assert(l.inputs@[i].sets(column));
        } else {
            let c = choose|c: int| 0 <= c < columns.len() && (#[trigger] columns[c])@ == column;
            assert(columns[c]@ == column);
        }
    }
    assert forall|name: Text|
        part_below(l, left, input, name) || part_among(
            l,
            left,
            input,
            columns,
            name,
        ) implies #[trigger] part_below(l, left, input + 1, name) by {
        if part_below(l, left, input, name) {
            let (i, column) = choose|i: int, column: Text|
                0 <= i < input && #[trigger] l.inputs@[i].sets(column) && column != placeless(
                    column,
                    false,
                ) && has_whole_left(left, i, placeless(column, false)) && name == carried_name(
                    l,
                    i,
                    column,
                );
            assert(l.inputs@[i].sets(column));
        } else {
            let c = choose|c: int|
                0 <= c < columns.len() && (#[trigger] columns[c])@ != placeless(columns[c]@, false)
                    && has_whole_left(left, input, placeless(columns[c]@, false)) && name
                    == carried_name(l, input, columns[c]@);
            assert(is_listed(columns, columns[c]@));
            assert(l.inputs@[input].sets(columns[c]@));
        }
    }
}

/// The wholes of one input more.
proof fn lemma_whole_more(
    l: Lowering,
    left: Seq<Left>,
    input: int,
    wholes: Names,
    listed: Seq<String>,
    name: Text,
)
    requires
        0 <= input,
        forall|w: Text| #[trigger] wholes.has(w) <==> has_whole_left(left, input, w),
        forall|w: Text| #[trigger] wholes.has(w) == is_listed(listed, w),
    ensures
        whole_below(l, left, input + 1, name) <==> whole_below(l, left, input, name) || exists|
            m: int,
        |
            0 <= m < listed.len() && name == carried_name(l, input, (#[trigger] listed[m])@),
{
    if whole_below(l, left, input + 1, name) {
        let (i, path) = choose|i: int, path: Text|
            0 <= i < input + 1 && #[trigger] has_whole_left(left, i, path) && name == carried_name(
                l,
                i,
                path,
            );
        if i == input {
            assert(wholes.has(path));
            let m = choose|m: int| 0 <= m < listed.len() && (#[trigger] listed[m])@ == path;
            assert(listed[m]@ == path);
        }
    }
    if whole_below(l, left, input, name) {
        let (i, path) = choose|i: int, path: Text|
            0 <= i < input && #[trigger] has_whole_left(left, i, path) && name == carried_name(
                l,
                i,
                path,
            );
        assert(has_whole_left(left, i, path));
    }
    if exists|m: int|
        0 <= m < listed.len() && name == carried_name(l, input, (#[trigger] listed[m])@) {
        let m = choose|m: int|
            0 <= m < listed.len() && name == carried_name(l, input, (#[trigger] listed[m])@);
        assert(is_listed(listed, listed[m]@));
        assert(wholes.has(listed[m]@));
        assert(has_whole_left(left, input, listed[m]@));
    }
}

/// The names that `mandatory` gives, as they are above the join.
proof fn lemma_mandatory_names(l: Lowering, input: int, kept: Seq<&str>, gone: Seq<String>)
    requires
        gone.len() == kept.len(),
        forall|m: int|
            0 <= m < kept.len() ==> (#[trigger] gone[m])@ == carried_name(l, input, kept[m]@),
        forall|k: int| 0 <= k < kept.len() ==> is_kept_field(#[trigger] kept[k]@),
        kept.len() > 0 ==> 0 <= input < l.inputs@.len() && (l.inputs@[input].source is Events
            || l.inputs@[input].source is Graph) && (forall|k: int|
            0 <= k < l.inputs@.len() && k != input ==> (#[trigger] l.inputs@[k]).source is Table),
        forall|n: int| #[trigger]
            only_own(l, n) ==> (l.inputs@[n].source is Events ==> input == n && kept.len() == 1
                && kept[0]@ == "metadata.enrichment_state"@) && (l.inputs@[n].source is Graph
                ==> input == n && kept.len() == 2 && kept[0]@ == "metadata.entity_type"@ && kept[1]@
                == "metadata.interval.start_time"@),
    ensures
        forall|name: Text| #[trigger] is_listed(gone, name) <==> is_mandatory_name(l, name),
{
    assert forall|name: Text| #[trigger] is_listed(gone, name) implies is_mandatory_name(
        l,
        name,
    ) by {
        let m = choose|m: int| 0 <= m < gone.len() && (#[trigger] gone[m])@ == name;
        assert(only_own(l, input));
        if l.inputs@[input].source is Events {
            assert(m == 0);
        } else {
            assert(m == 0 || m == 1);
        }
    }
    assert forall|name: Text| #[trigger] is_mandatory_name(l, name) implies is_listed(
        gone,
        name,
    ) by {
        let n = choose|n: int| #[trigger]
            only_own(l, n) && (l.inputs@[n].source is Events && name == carried_name(
                l,
                n,
                "metadata.enrichment_state"@,
            ) || l.inputs@[n].source is Graph && (name == carried_name(
                l,
                n,
                "metadata.entity_type"@,
            ) || name == carried_name(l, n, "metadata.interval.start_time"@)));
        if l.inputs@[n].source is Events || name == carried_name(l, n, "metadata.entity_type"@) {
            assert(gone[0]@ == name);
        } else {
            assert(gone[1]@ == name);
        }
    }
}

/// Where the steps after the rows stand: on rows of groups or of single events.
pub(super) open spec fn ctx_of(grouped: bool) -> Ctx {
    if grouped {
        Ctx::Grouped
    } else {
        Ctx::Above
    }
}

/// The steps of `select` and `unselect`: none, as in a stage, or one for each section.
pub(super) open spec fn shown_steps(
    staged: bool,
    parts: Query,
    shown: Seq<(After, ByteSpan)>,
) -> bool {
    &&& shown.len() == if staged {
        0int
    } else {
        (parts.select@.len() + parts.unselect@.len()) as int
    }
    &&& forall|k: int|
        0 <= k < shown.len() ==> if k < parts.select@.len() {
            (#[trigger] shown[k]).0 is Select
        } else {
            shown[k].0 is Unselect
        }
}

/// Whether the steps after the rows of a query are, section by section, what it says: those
/// of `dedup`; where there are copies, as `asked` was asked, one row of each combination of the
/// inputs' rows and what is shown of them; one for each section of `limit`; one for each line
/// of `export`; those of `select` and `unselect`; those of the options.
#[verifier::prophetic]
pub(super) open spec fn in_sections(
    first: Lowering,
    parts: Query,
    grouped: bool,
    asked: Lowering,
    copies: bool,
    dedup: Seq<(After, ByteSpan)>,
    once: Seq<(After, ByteSpan)>,
    sorted: Seq<(After, ByteSpan)>,
    export: Seq<(After, ByteSpan)>,
    shown: Seq<(After, ByteSpan)>,
    options: Seq<(After, ByteSpan)>,
) -> bool {
    let ctx = ctx_of(grouped);
    let unknown = unknown_options(parts.options@);
    let held = option_said(parts.options@, "suppression_window"@) is Some;
    &&& forall|k: int| 0 <= k < dedup.len() ==> (#[trigger] dedup[k]).0 is Keep
    &&& proved_in(first) && parts.dedup@.len() == 1 && parts.dedup@[0].of@.len() > 0
        && list_covered(parts.dedup@[0].of@) && no_repeated_key(first, ctx, parts.dedup@[0].of@)
        ==> dedup.len() == 1 && exists|then: Lowering| #[trigger]
        dedup_step(first, then, ctx, parts.dedup@[0].of@, dedup[0].0)
    &&& copies == (asked.search && asked.rows && exists|i: int|
        0 <= i < asked.inputs@.len() && #[trigger] asked.inputs@[i].unnests_some())
    &&& call_ensures(Lowering::copies, (&asked,), copies)
    &&& once.len() == if copies {
        1int
    } else {
        0int
    }
    &&& copies ==> (once[0].0 matches After::Keep(n, per, order) && n == 1 && per.of().len()
        >= asked.inputs@.len() && (parts.limit@.len() == 0 ==> order.0@.len() == 0))
    &&& sorted.len() == parts.limit@.len()
    &&& forall|k: int| 0 <= k < sorted.len() ==> (#[trigger] sorted[k]).0 is Keep
    &&& export.len() == parts.export@.len()
    &&& forall|k: int|
        0 <= k < export.len() ==> (#[trigger] export[k]).0 is Export || export[k].0 is Write
    &&& exists|staged: bool| #[trigger] shown_steps(staged, parts, shown)
    &&& options.len() == unknown + if held {
        1int
    } else {
        0int
    }
    &&& forall|k: int| 0 <= k < unknown ==> (#[trigger] options[k]).0 is Option
    &&& held ==> options.last().0 is Suppression
}

/// What `shown_alone` makes of the steps where a search of events beside tables has no
/// `select`, as `beside_tables` says.
#[verifier::prophetic]
pub(super) open spec fn alone_said(
    l: Lowering,
    own: Option<usize>,
    at: ByteSpan,
    was: Seq<(After, ByteSpan)>,
    is: Seq<(After, ByteSpan)>,
) -> bool {
    &&& call_ensures(Lowering::beside_tables, (&l,), own)
    &&& match own {
        Some(own) => shown_as_one(l, own as int, at, was, is),
        None => is == was,
    }
}

/// What the steps of the sections, `raw`, are above the join: each write says which columns
/// a join made, and with no `select` a search beside tables shows its fields by one step.
#[verifier::prophetic]
pub(super) open spec fn said_above(
    l: Lowering,
    parts: Query,
    raw: Seq<(After, ByteSpan)>,
    r: Seq<(After, ByteSpan)>,
) -> bool {
    exists|joined: Seq<(After, ByteSpan)>|
        #![trigger joined.len()]
        {
            &&& joined.len() == raw.len()
            &&& forall|k: int| 0 <= k < raw.len() ==> joined_said(l, raw[k], #[trigger] joined[k])
            &&& parts.select@.len() > 0 ==> r == joined
            &&& parts.select@.len() == 0 ==> exists|own: Option<usize>, at: ByteSpan| #[trigger]
                alone_said(l, own, at, joined, r)
        }
}

/// What `tail` gives: the steps section by section ([`in_sections`]); above the join each
/// write then says which columns a join made, and with no `select` the fields of a search beside
/// tables are shown by one step.
#[verifier::prophetic]
pub(super) open spec fn tail_gives(
    first: Lowering,
    l: Lowering,
    parts: Query,
    grouped: bool,
    r: Seq<(After, ByteSpan)>,
) -> bool {
    exists|
        asked: Lowering,
        copies: bool,
        dedup: Seq<(After, ByteSpan)>,
        once: Seq<(After, ByteSpan)>,
        sorted: Seq<(After, ByteSpan)>,
        export: Seq<(After, ByteSpan)>,
        shown: Seq<(After, ByteSpan)>,
        options: Seq<(After, ByteSpan)>,
    |
        #![trigger in_sections(first, parts, grouped, asked, copies, dedup, once, sorted, export, shown, options)]
        {
            let raw = dedup + once + sorted + export + shown + options;
            &&& in_sections(
                first,
                parts,
                grouped,
                asked,
                copies,
                dedup,
                once,
                sorted,
                export,
                shown,
                options,
            )
            &&& grouped ==> r == raw
            &&& !grouped ==> said_above(l, parts, raw, r)
        }
}

/// The steps that are, section by section, what a query says are what `tail` gives.
proof fn lemma_tail_gives(
    first: Lowering,
    l: Lowering,
    parts: Query,
    grouped: bool,
    asked: Lowering,
    copies: bool,
    dedup: Seq<(After, ByteSpan)>,
    once: Seq<(After, ByteSpan)>,
    sorted: Seq<(After, ByteSpan)>,
    export: Seq<(After, ByteSpan)>,
    shown: Seq<(After, ByteSpan)>,
    options: Seq<(After, ByteSpan)>,
    r: Seq<(After, ByteSpan)>,
)
    requires
        in_sections(
            first,
            parts,
            grouped,
            asked,
            copies,
            dedup,
            once,
            sorted,
            export,
            shown,
            options,
        ),
        grouped ==> r == dedup + once + sorted + export + shown + options,
        !grouped ==> said_above(l, parts, dedup + once + sorted + export + shown + options, r),
    ensures
        tail_gives(first, l, parts, grouped, r),
{
}

/// A name behind a prefix that it starts with, or as it is.
pub(super) open spec fn bare(name: Text, prefix: Text) -> Text {
    if prefix.is_prefix_of(name) {
        name.subrange(prefix.len() as int, name.len() as int)
    } else {
        name
    }
}

/// Whether a step is the box of an option.
pub(super) open spec fn is_option_box(step: After) -> bool {
    step is Option || step is Suppression
}

/// Whether `n` is where the first box of an option stands, or the end.
pub(super) open spec fn is_first_box(steps: Seq<(After, ByteSpan)>, n: int) -> bool {
    &&& 0 <= n <= steps.len()
    &&& forall|k: int| 0 <= k < n ==> !is_option_box((#[trigger] steps[k]).0)
    &&& n < steps.len() ==> is_option_box(steps[n].0)
}

/// The steps that are no `unselect`, in order.
pub(super) open spec fn others(steps: Seq<(After, ByteSpan)>) -> Seq<(After, ByteSpan)>
    decreases steps.len(),
{
    if steps.len() == 0 {
        Seq::empty()
    } else if steps.last().0 is Unselect {
        others(steps.drop_last())
    } else {
        others(steps.drop_last()).push(steps.last())
    }
}

/// How many other steps stand before the last `unselect`, and where that is written.
pub(super) open spec fn last_unselect(steps: Seq<(After, ByteSpan)>) -> Option<(int, ByteSpan)>
    decreases steps.len(),
{
    if steps.len() == 0 {
        None
    } else if steps.last().0 is Unselect {
        Some((others(steps.drop_last()).len() as int, steps.last().1))
    } else {
        last_unselect(steps.drop_last())
    }
}

/// Whether an `unselect` of the steps lists a column that goes by this name without `prefix`.
pub(super) open spec fn bare_listed(
    steps: Seq<(After, ByteSpan)>,
    prefix: Text,
    name: Text,
) -> bool {
    exists|k: int| 0 <= k < steps.len() && #[trigger] lists_bare(steps[k].0, prefix, name)
}

/// Whether a step is an `unselect` that lists a column that goes by this name without `prefix`.
pub(super) open spec fn lists_bare(step: After, prefix: Text, name: Text) -> bool {
    step matches After::Unselect(listed) && exists|m: int|
        0 <= m < listed@.len() && name == bare((#[trigger] listed@[m])@, prefix)
}

/// Whether `under_name` of an input, whose answers `unders` are, names a column that the one
/// step takes: any of the own event, and of another input the mark of its rows.
pub(super) open spec fn named_under(
    l: Lowering,
    own: int,
    unders: Seq<Vec<(String, Term)>>,
    name: Text,
) -> bool {
    exists|i: int, k: int|
        0 <= i < unders.len() && 0 <= k < unders[i]@.len() && (#[trigger] unders[i]@[k]).0@ == name
            && (i == own || name == above(l.inputs@[i], ROW@))
}

/// What the steps are behind `shown_alone`: every other step in order, and one `unselect`
/// where the last one stood, else before the options' boxes. It names what they listed without
/// the own event's prefix, each column of the own event and the mark of each other input.
#[verifier::prophetic]
pub(super) open spec fn shown_as_one(
    l: Lowering,
    own: int,
    at: ByteSpan,
    was: Seq<(After, ByteSpan)>,
    is: Seq<(After, ByteSpan)>,
) -> bool {
    exists|place: int, span: ByteSpan, names: Vec<String>, unders: Seq<Vec<(String, Term)>>|
        #![trigger others(was).insert(place, (After::Unselect(names), span)), named_under(l, own, unders, Seq::empty())]
        {
            &&& is == others(was).insert(place, (After::Unselect(names), span))
            &&& match last_unselect(was) {
                Some((stood, said)) => place == stood && span == said,
                None => is_first_box(was, place) && span == at,
            }
            &&& unders.len() == l.inputs@.len()
            &&& forall|n: int|
                0 <= n < unders.len() ==> call_ensures(
                    Lowering::under_name,
                    (&l, n as usize, at),
                    #[trigger] unders[n],
                )
            &&& forall|name: Text| #[trigger]
                is_listed(names@, name) <==> bare_listed(
                    was,
                    above(l.inputs@[own], Seq::empty()),
                    name,
                ) || named_under(l, own, unders, name)
        }
}

/// What one step more lists.
proof fn lemma_bare_more(steps: Seq<(After, ByteSpan)>, more: (After, ByteSpan), prefix: Text)
    ensures
        forall|name: Text| #[trigger]
            bare_listed(steps.push(more), prefix, name) <==> bare_listed(steps, prefix, name)
                || lists_bare(more.0, prefix, name),
{
    let all = steps.push(more);
    assert forall|name: Text| #[trigger] bare_listed(all, prefix, name) implies bare_listed(
        steps,
        prefix,
        name,
    ) || lists_bare(more.0, prefix, name) by {
        let k = choose|k: int| 0 <= k < all.len() && #[trigger] lists_bare(all[k].0, prefix, name);
        if k < steps.len() {
            assert(steps[k] == all[k]);
        }
    }
    assert forall|name: Text|
        bare_listed(steps, prefix, name) || lists_bare(
            more.0,
            prefix,
            name,
        ) implies #[trigger] bare_listed(all, prefix, name) by {
        if bare_listed(steps, prefix, name) {
            let k = choose|k: int|
                0 <= k < steps.len() && #[trigger] lists_bare(steps[k].0, prefix, name);
            assert(all[k] == steps[k]);
        } else {
            assert(all[steps.len() as int] == more);
        }
    }
}

/// What the columns of one input more name.
proof fn lemma_under_more(
    l: Lowering,
    own: int,
    unders: Seq<Vec<(String, Term)>>,
    more: Vec<(String, Term)>,
)
    ensures
        forall|name: Text| #[trigger]
            named_under(l, own, unders.push(more), name) <==> named_under(l, own, unders, name)
                || exists|m: int|
                0 <= m < more@.len() && (#[trigger] more@[m]).0@ == name && (unders.len() == own
                    || name == above(l.inputs@[unders.len() as int], ROW@)),
{
    let all = unders.push(more);
    let last = unders.len() as int;
    assert forall|name: Text| #[trigger] named_under(l, own, all, name) implies named_under(
        l,
        own,
        unders,
        name,
    ) || exists|m: int|
        0 <= m < more@.len() && (#[trigger] more@[m]).0@ == name && (last == own || name == above(
            l.inputs@[last],
            ROW@,
        )) by {
        let (i, k) = choose|i: int, k: int|
            0 <= i < all.len() && 0 <= k < all[i]@.len() && (#[trigger] all[i]@[k]).0@ == name && (i
                == own || name == above(l.inputs@[i], ROW@));
        if i < last {
            assert(unders[i] == all[i]);
        } else {
            assert(more@[k].0@ == name);
        }
    }
    assert forall|name: Text|
        named_under(l, own, unders, name) || (exists|m: int|
            0 <= m < more@.len() && (#[trigger] more@[m]).0@ == name && (last == own || name
                == above(l.inputs@[last], ROW@))) implies #[trigger] named_under(
        l,
        own,
        all,
        name,
    ) by {
        if named_under(l, own, unders, name) {
            let (i, k) = choose|i: int, k: int|
                0 <= i < unders.len() && 0 <= k < unders[i]@.len() && (#[trigger] unders[i]@[k]).0@
                    == name && (i == own || name == above(l.inputs@[i], ROW@));
            assert(all[i] == unders[i]);
        } else {
            let m = choose|m: int|
                0 <= m < more@.len() && (#[trigger] more@[m]).0@ == name && (last == own || name
                    == above(l.inputs@[last], ROW@));
            assert(all[last]@[m] == more@[m]);
        }
    }
}

/// Whether `held` is an answer to whether a listed part is shown whole: of a field it is read
/// of an event or an entity, a part of a map or of a repeated field, and of any other part no.
pub(super) open spec fn contained(l: Lowering, e: Part, held: bool) -> bool {
    if held {
        &&& e.is is Field || e.is is Column
        &&& e.is matches Kind::Field(path) ==> (located(l, path) matches Some((input, said)) && !(
        l.inputs@[input].source is Stage || l.inputs@[input].source is Table) && exists|
            typed: Seq<Step>,
            whole: fields::Path,
        |
            #![trigger all_said(typed), reads_part(typed, whole)]
            all_said(typed) == said && is_whole_of(l.inputs@[input].source, typed, whole)
                && reads_part(typed, whole))
    } else {
        e.is matches Kind::Field(path) ==> (located(l, path) matches Some((input, said))
            ==> l.inputs@[input].source is Stage || l.inputs@[input].source is Table || exists|
            typed: Seq<Step>,
            whole: fields::Path,
        |
            #![trigger all_said(typed), reads_part(typed, whole)]
            all_said(typed) == said && is_whole_of(l.inputs@[input].source, typed, whole)
                && !reads_part(typed, whole))
    }
}

/// What `select` lists where it changes the rows: nothing in a stage.
pub(super) open spec fn selected(l: Lowering, parts: Query) -> Seq<Part> {
    if l.staged {
        Seq::empty()
    } else {
        listed_of(parts.select@)
    }
}

/// The parts that are not held, in order.
pub(super) open spec fn unheld(parts: Seq<Part>, held: Seq<bool>) -> Seq<Part>
    decreases parts.len(),
{
    if parts.len() == 0 {
        Seq::empty()
    } else if held.last() {
        unheld(parts.drop_last(), held.drop_last())
    } else {
        unheld(parts.drop_last(), held.drop_last()).push(parts.last())
    }
}

/// The values of the arguments of a call that have one.
pub(super) open spec fn values_of(args: Seq<opentide_yaral::reading::Argument>) -> Seq<Part> {
    valued(args).map_values(|a: opentide_yaral::reading::Argument| a.value->0)
}

/// What the lines of `export` that write send.
pub(super) open spec fn sent(lines: Seq<Line>) -> Seq<Part>
    decreases lines.len(),
{
    if lines.len() == 0 {
        Seq::empty()
    } else {
        sent(lines.drop_last()) + match lines.last().says {
            Says::Part(Part { at, is: Kind::Write(call) }) => values_of(call.args@),
            _ => Seq::empty(),
        }
    }
}

/// No section lists nothing.
proof fn lemma_listed_none(sections: Seq<Listed>)
    requires
        sections.len() == 0,
    ensures
        listed_of(sections) == Seq::<Part>::empty(),
{
    assert(sections.map_values(|s: Listed| s.of@) =~= Seq::empty());
    assert(listed_of(sections) =~= Seq::<Part>::empty());
}

/// What one section more lists.
proof fn lemma_listed_more(sections: Seq<Listed>, more: Listed)
    ensures
        listed_of(sections.push(more)) == listed_of(sections) + more.of@,
{
    let of = sections.map_values(|s: Listed| s.of@);
    assert(sections.push(more).map_values(|s: Listed| s.of@) =~= of.push(more.of@));
    of.lemma_flatten_push(more.of@);
}

/// What the first lines send is the start of what all send.
proof fn lemma_sent_within(lines: Seq<Line>, n: int)
    requires
        0 <= n <= lines.len(),
    ensures
        sent(lines.take(n)).len() <= sent(lines).len(),
        forall|k: int|
            0 <= k < sent(lines.take(n)).len() ==> #[trigger] sent(lines)[k] == sent(
                lines.take(n),
            )[k],
    decreases lines.len(),
{
    if n == lines.len() {
        assert(lines.take(n) =~= lines);
    } else {
        let rest = lines.drop_last();
        lemma_sent_within(rest, n);
        assert(rest.take(n) =~= lines.take(n));
    }
}

/// The values of the first arguments are the start of the values of all.
proof fn lemma_valued_within(args: Seq<opentide_yaral::reading::Argument>, n: int)
    requires
        0 <= n <= args.len(),
    ensures
        values_of(args.take(n)).len() <= values_of(args).len(),
        forall|k: int|
            0 <= k < values_of(args.take(n)).len() ==> #[trigger] values_of(args)[k] == values_of(
                args.take(n),
            )[k],
    decreases args.len(),
{
    if n == args.len() {
        assert(args.take(n) =~= args);
    } else {
        let rest = args.drop_last();
        lemma_valued_within(rest, n);
        assert(rest.take(n) =~= args.take(n));
        assert forall|k: int| 0 <= k < values_of(rest).len() implies #[trigger] values_of(args)[k]
            == values_of(rest)[k] by {
            if args.last().value is Some {
                assert(valued(args) == valued(rest).push(args.last()));
            }
        }
    }
}

/// The names of the fields of some steps before the first key.
pub(super) open spec fn names_before_key(steps: Seq<Step>) -> Seq<Text>
    decreases steps.len(),
{
    if steps.len() == 0 {
        Seq::empty()
    } else {
        match steps[0] {
            Step::Field { name, .. } => seq![name@] + names_before_key(steps.skip(1)),
            Step::Index(_) => names_before_key(steps.skip(1)),
            _ => Seq::empty(),
        }
    }
}

/// Whether written steps are these names.
pub(super) open spec fn names_raw(raw: Seq<Raw>, names: Seq<Text>) -> bool {
    &&& raw.len() == names.len()
    &&& forall|k: int|
        0 <= k < names.len() ==> ((#[trigger] raw[k]) matches Raw::Name(n) && n@ == names[k])
}

/// The root that the fields of an input are read from.
pub(super) open spec fn root_of_source(source: Source) -> fields::Root {
    match source {
        Source::Graph => fields::Root::Entity,
        Source::Detections => fields::Root::Detection,
        _ => fields::Root::Event,
    }
}

/// Whether a path is that of the whole that holds what `typed` reads: the names before the
/// first key, typed by the catalogue.
pub(super) open spec fn is_whole_of(source: Source, typed: Seq<Step>, whole: fields::Path) -> bool {
    exists|raw: Seq<Raw>| #[trigger]
        names_raw(raw, names_before_key(typed)) && all_said(whole.steps@) == walked(
            meant(root_of_source(source)),
            raw,
        ).steps
}

/// Whether `typed` reads a part of a map or of a repeated field.
pub(super) open spec fn reads_part(typed: Seq<Step>, whole: fields::Path) -> bool {
    whole.steps@.len() != typed.len() || repeats_in(whole.steps@)
}

/// The names of the steps before the first key, of one step more behind steps without a key.
proof fn lemma_names_push(steps: Seq<Step>, step: Step)
    requires
        forall|k: int| 0 <= k < steps.len() ==> (#[trigger] steps[k] is Field || steps[k] is Index),
        step is Field || step is Index,
    ensures
        names_before_key(steps.push(step)) == names_before_key(steps) + (if let Step::Field {
            name,
            ..
        } = step {
            seq![name@]
        } else {
            Seq::empty()
        }),
    decreases steps.len(),
{
    let all = steps.push(step);
    let more = if let Step::Field { name, .. } = step {
        seq![name@]
    } else {
        Seq::<Text>::empty()
    };
    if steps.len() == 0 {
        assert(all.skip(1) =~= Seq::<Step>::empty());
        assert(names_before_key(all.skip(1)) =~= Seq::<Text>::empty());
        assert(all[0] == step);
        assert(names_before_key(all) =~= names_before_key(steps) + more);
    } else {
        let rest = steps.skip(1);
        assert forall|k: int| 0 <= k < rest.len() implies (#[trigger] rest[k] is Field
            || rest[k] is Index) by {
            assert(rest[k] == steps[k + 1]);
        }
        lemma_names_push(rest, step);
        assert(all.skip(1) =~= rest.push(step));
        assert(all[0] == steps[0]);
        assert(steps[0] is Field || steps[0] is Index);
        assert(names_before_key(all) =~= names_before_key(steps) + more);
    }
}

/// Whether some names have one.
pub(super) open spec fn is_listed(names: Seq<String>, name: Text) -> bool {
    exists|k: int| 0 <= k < names.len() && (#[trigger] names[k])@ == name
}

/// Whether one of the first `n` inputs has a column that is named this above the join.
pub(super) open spec fn made_below(l: Lowering, n: int, name: Text) -> bool {
    exists|i: int, column: Text|
        0 <= i < n && #[trigger] l.inputs@[i].sets(column) && name == carried_name(l, i, column)
}

/// Whether a name above the join is that of a column that an input made.
pub(super) open spec fn made_by_join(l: Lowering, name: Text) -> bool {
    made_below(l, l.inputs@.len() as int, name)
}

/// What a step is once each write says which of its columns a join has made.
pub(super) open spec fn joined_said(
    l: Lowering,
    was: (After, ByteSpan),
    is: (After, ByteSpan),
) -> bool {
    match was.0 {
        After::Write(table, set, joined) => is.1 == was.1 && (is.0 matches After::Write(t, s, j)
            && t == table && s == set && texts_of(j@) == texts_of(joined@) + names_of(set@).filter(
            |name: Text| made_by_join(l, name),
        )),
        _ => is == was,
    }
}

/// The names of one input more.
proof fn lemma_made_more(
    l: Lowering,
    input: int,
    before: Seq<String>,
    made: Seq<String>,
    columns: Seq<String>,
)
    requires
        0 <= input < l.inputs@.len(),
        made.len() == before.len() + columns.len(),
        forall|k: int| 0 <= k < before.len() ==> #[trigger] made[k] == before[k],
        forall|k: int|
            0 <= k < columns.len() ==> (#[trigger] made[before.len() + k])@ == carried_name(
                l,
                input,
                columns[k]@,
            ),
        forall|name: Text| #[trigger] l.inputs@[input].sets(name) <==> is_listed(columns, name),
        forall|name: Text| #[trigger] is_listed(before, name) <==> made_below(l, input, name),
    ensures
        forall|name: Text| #[trigger] is_listed(made, name) <==> made_below(l, input + 1, name),
{
    assert forall|name: Text| #[trigger] is_listed(made, name) implies made_below(
        l,
        input + 1,
        name,
    ) by {
        let k = choose|k: int| 0 <= k < made.len() && (#[trigger] made[k])@ == name;
        if k < before.len() {
            assert(before[k]@ == name);
            assert(is_listed(before, name));
            let (i, column) = choose|i: int, column: Text|
                0 <= i < input && #[trigger] l.inputs@[i].sets(column) && name == carried_name(
                    l,
                    i,
                    column,
                );
            assert(l.inputs@[i].sets(column));
        } else {
            let c = k - before.len();
            assert(made[before.len() + c]@ == name);
            assert(columns[c]@ == columns[c]@);
            assert(is_listed(columns, columns[c]@));
            assert(l.inputs@[input].sets(columns[c]@));
        }
    }
    assert forall|name: Text| #[trigger] made_below(l, input + 1, name) implies is_listed(
        made,
        name,
    ) by {
        let (i, column) = choose|i: int, column: Text|
            0 <= i < input + 1 && #[trigger] l.inputs@[i].sets(column) && name == carried_name(
                l,
                i,
                column,
            );
        if i < input {
            assert(made_below(l, input, name));
            assert(is_listed(before, name));
            let k = choose|k: int| 0 <= k < before.len() && (#[trigger] before[k])@ == name;
            assert(made[k]@ == name);
        } else {
            assert(l.inputs@[input].sets(column));
            let c = choose|c: int| 0 <= c < columns.len() && (#[trigger] columns[c])@ == column;
            assert(made[before.len() + c]@ == name);
        }
    }
}

/// Whether one of some columns has a name.
pub(super) open spec fn has_named(set: Seq<(String, Term)>, name: Seq<char>) -> bool {
    exists|j: int| 0 <= j < set.len() && (#[trigger] set[j]).0@ == name
}

/// The arguments that have a value, in order.
pub(super) open spec fn valued(of: Seq<opentide_yaral::reading::Argument>) -> Seq<
    opentide_yaral::reading::Argument,
>
    decreases of.len(),
{
    if of.len() == 0 {
        Seq::empty()
    } else if of.last().value is Some {
        valued(of.drop_last()).push(of.last())
    } else {
        valued(of.drop_last())
    }
}

/// How many of the settings of `options` are neither of the two that the page has.
pub(super) open spec fn unknown_options(of: Seq<Setting>) -> int
    decreases of.len(),
{
    if of.len() == 0 {
        0
    } else {
        unknown_options(of.drop_last()) + if of.last().name@ == "allow_zero_values"@
            || of.last().name@ == "suppression_window"@ {
            0int
        } else {
            1int
        }
    }
}

} // verus!
verus! {

/// A text behind the `$`s that it starts with.
pub(super) open spec fn without_dollars(text: Seq<char>) -> Seq<char>
    decreases text.len(),
{
    if text.len() > 0 && text[0] == '$' {
        without_dollars(text.subrange(1, text.len() as int))
    } else {
        text
    }
}

} // verus!
/// The text of what is no field, as a column's name.
#[verus_verify]
#[verus_spec(r =>
    ensures
        r@ == without_dollars(session.written_at(e.at)),
)]
fn written_alone(session: &Session<'_>, e: &Part) -> String {
    let text = session.written(e.at);
    let n = text.unicode_len();
    let mut i = 0;
    proof! { assert(text@.subrange(0, n as int) =~= text@); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= n,
            n == text@.len(),
            without_dollars(text@) == without_dollars(text@.subrange(i as int, n as int)),
        decreases n - i,
    ))]
    while i < n && text.get_char(i) == '$' {
        proof! {
            assert(text@.subrange(i as int, n as int).subrange(1, n - i) =~= text@.subrange(i + 1, n as int));
        }
        i += 1;
    }
    text.substring_char(i, n).to_owned()
}
