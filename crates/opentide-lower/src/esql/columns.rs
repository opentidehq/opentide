//! `KEEP`, `DROP` and `RENAME`.
//!
//! Verus: proved in #5242
//!
//! `DROP` is proved in the frame of `staged` against
//! `stages::project_command`: see `columns_proof`.

use opentide_core::ByteSpan;
use opentide_esql::reading::{Pattern, Rename};
#[cfg(verus_keep_ghost)]
use opentide_semantics::canonical::{get, member};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::nodes::fits_name;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value, one, own, value_at};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::columns_proof::{
    Moves, apart, dropped_step, drops, is_moved, keeps_say, kept_as, kept_row, known_to,
    lemma_doubled_one, lemma_gives_drop, lemma_gives_dropped, lemma_gives_keep, lemma_keep_made,
    lemma_like_stored, lemma_map_read, lemma_map_remakes, lemma_same_remakes, lemma_sort_own,
    map_read, named_turns, no_names, own_column, project_step, remakes, row_maker, same_row,
    sayable, sets_say, standing, starred, texts_in, tidy, tidy_row,
};
use super::expr::{Column, Columns, Env, Lower};
#[cfg(verus_keep_ghost)]
use super::fits::{cols_of, column_of, extends, keeps, known_of};
#[cfg(verus_keep_ghost)]
use super::known_proof::lemma_known_more;
#[cfg(verus_keep_ghost)]
use super::meaning;
#[cfg(verus_keep_ghost)]
use super::others::asks_whole;
use super::others::{places_of_clauses, places_of_patterns};
use super::plan_is_at;
#[cfg(verus_keep_ghost)]
use super::renamed_proof::{
    all_there, goes_or_stays, is_renamed, lemma_gives_rename, now_names, rename_step, renamed_from,
    renames_say,
};
#[cfg(verus_keep_ghost)]
use super::sorted_proof::{Turns, sort_column, turned};
#[cfg(verus_keep_ghost)]
use super::staged::{How, gives, then};
#[cfg(verus_keep_ghost)]
use super::stages::{
    Flow, all_named, all_read, fits_pieces, matched_by, piece_texts, projected_columns,
};
#[cfg(verus_keep_ghost)]
use super::value::doubled;
use super::value::stored;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Plan, Term};
#[cfg(verus_keep_ghost)]
use crate::made::nodes::is_node;
#[cfg(verus_keep_ghost)]
use crate::made::{each, each_pair, put_in, says_plan};
use crate::words::BoxRows;

verus! {

broadcast use {super::fits::lemma_extends_refl, super::fits::lemma_extends_trans};

/// The texts of a list of lists.
pub(super) open spec fn texts_of(patterns: Seq<Vec<String>>) -> Seq<Seq<Text>> {
    patterns.map_values(|p: Vec<String>| texts_in(p@))
}

/// Whether some names and some patterns take the names that a command lists: a pattern
/// has a star.
pub(super) open spec fn lists(
    of: Seq<Pattern>,
    names: Seq<String>,
    patterns: Seq<Vec<String>>,
) -> bool {
    &&& all_read(of)
    &&& forall|name: Text| #[trigger]
        matched_by(piece_texts(of), name) == (texts_in(names).contains(name) || matched_by(
            texts_of(patterns),
            name,
        ))
    &&& forall|name: Text| #[trigger]
        texts_in(names).contains(name) == piece_texts(of).contains(seq![name])
    &&& forall|i: int| 0 <= i < patterns.len() ==> (#[trigger] patterns[i])@.len() > 1
    &&& forall|i: int|
        0 <= i < patterns.len() ==> piece_texts(of).contains(#[trigger] texts_of(patterns)[i])
    &&& (patterns.len() > 0) == exists|i: int|
        0 <= i < of.len() && (#[trigger] piece_texts(of)[i]).len() > 1
}

/// Whether the pieces from one on fit what is left of a name from a place on.
spec fn later(pieces: Seq<Text>, i: int, name: Text, from: int) -> bool {
    exists|k: int| from <= k <= name.len() && fits_pieces(pieces.skip(i), #[trigger] name.skip(k))
}

/// Whether a text has another at a place.
spec fn has_at(of: Text, at: int, part: Text) -> bool {
    at + part.len() <= of.len() && of.subrange(at, at + part.len()) == part
}

/// The first place of a piece is as good as any later one.
proof fn lemma_first_piece(pieces: Seq<Text>, i: int, name: Text, from: int, p: int)
    requires
        0 <= i < pieces.len() - 1,
        0 <= from <= p,
        has_at(name, p, pieces[i]),
        forall|q: int| from <= q < p ==> !#[trigger] has_at(name, q, pieces[i]),
    ensures
        later(pieces, i, name, from) == later(pieces, i + 1, name, p + pieces[i].len()),
{
    let here = pieces.skip(i);
    let len = pieces[i].len() as int;
    assert(here[0] == pieces[i]);
    assert(here.skip(1) =~= pieces.skip(i + 1));
    if later(pieces, i, name, from) {
        let k = choose|k: int|
            from <= k <= name.len() && fits_pieces(here, #[trigger] name.skip(k));
        let rest = name.skip(k);
        assert(rest.take(len) =~= name.subrange(k, k + len));
        assert(has_at(name, k, pieces[i]));
        let j = choose|j: int|
            len <= j <= rest.len() && fits_pieces(here.skip(1), #[trigger] rest.skip(j));
        assert(rest.skip(j) =~= name.skip(k + j));
    }
    if later(pieces, i + 1, name, p + len) {
        let k = choose|k: int|
            p + len <= k <= name.len() && fits_pieces(pieces.skip(i + 1), #[trigger] name.skip(k));
        let rest = name.skip(p);
        assert(rest.take(len) =~= name.subrange(p, p + len));
        assert(rest.skip(k - p) =~= name.skip(k));
        assert(fits_pieces(here, name.skip(p)));
    }
}

/// A piece that is nowhere fits nothing.
proof fn lemma_no_piece(pieces: Seq<Text>, i: int, name: Text, from: int)
    requires
        0 <= i < pieces.len() - 1,
        0 <= from,
        forall|q: int| from <= q ==> !#[trigger] has_at(name, q, pieces[i]),
    ensures
        !later(pieces, i, name, from),
{
    let here = pieces.skip(i);
    let len = pieces[i].len() as int;
    assert(here[0] == pieces[i]);
    if later(pieces, i, name, from) {
        let k = choose|k: int|
            from <= k <= name.len() && fits_pieces(here, #[trigger] name.skip(k));
        assert(name.skip(k).take(len) =~= name.subrange(k, k + len));
        assert(has_at(name, k, pieces[i]));
    }
}

/// The last piece ends the name.
proof fn lemma_last_piece(pieces: Seq<Text>, name: Text, from: int)
    requires
        pieces.len() > 0,
        0 <= from <= name.len(),
    ensures
        later(pieces, pieces.len() - 1, name, from) == (from <= name.len() - pieces.last().len()
            && has_at(name, name.len() - pieces.last().len(), pieces.last())),
{
    let i = pieces.len() - 1;
    let last = pieces[i];
    assert(pieces.skip(i) =~= seq![last]);
    if later(pieces, i, name, from) {
        let k = choose|k: int|
            from <= k <= name.len() && fits_pieces(pieces.skip(i), #[trigger] name.skip(k));
        assert(name.skip(k) == last);
        assert(name.subrange(k, k + last.len()) =~= last);
    }
    let k = name.len() - last.len();
    if from <= k && has_at(name, k, last) {
        assert(name.skip(k) =~= name.subrange(k, k + last.len()));
        assert(fits_pieces(pieces.skip(i), name.skip(k)));
    }
}

} // verus!

/// The characters of a text.
#[verus_spec(r =>
    ensures
        r@ == of@,
)]
pub(super) fn chars_of(of: &str) -> Vec<char> {
    let mut all = Vec::new();
    #[cfg_attr(verus_keep_ghost, verus_spec(it =>
        invariant
            it.seq() == of@,
            all@ == of@.take(it.index@ as int),
    ))]
    for c in of.chars() {
        proof! { assert(of@.take(it.index@ + 1) =~= of@.take(it.index@ as int).push(c)); }
        all.push(c);
    }
    proof! { assert(of@.take(of@.len() as int) =~= of@); }
    all
}

/// Whether a text has another at a place.
#[verus_spec(r =>
    requires
        at <= of@.len(),
    ensures
        r == has_at(of@, at as int, part@),
)]
fn is_at(of: &[char], at: usize, part: &[char]) -> bool {
    let len = of.len();
    if len - at < part.len() {
        return false;
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            len == of@.len(),
            i <= part@.len(),
            at + part@.len() <= of@.len(),
            forall|k: int| 0 <= k < i ==> of@[at + k] == #[trigger] part@[k],
        decreases part@.len() - i,
    ))]
    while i < part.len() {
        if of[at + i] != part[i] {
            proof! { assert(of@.subrange(at as int, at + part@.len())[i as int] != part@[i as int]); }
            return false;
        }
        i += 1;
    }
    proof! { assert(of@.subrange(at as int, at + part@.len()) =~= part@); }
    true
}

/// The first place, from one on, at which a text has another.
#[verus_spec(r =>
    requires
        from <= of@.len(),
    ensures
        match r {
            Some(p) => from <= p && has_at(of@, p as int, part@) && forall|q: int|
                from <= q < p ==> !#[trigger] has_at(of@, q, part@),
            None => forall|q: int| from <= q ==> !#[trigger] has_at(of@, q, part@),
        },
)]
fn first_at(of: &[char], from: usize, part: &[char]) -> Option<usize> {
    let mut at = from;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant_except_break
            from <= at <= of@.len(),
            forall|q: int| from <= q < at ==> !#[trigger] has_at(of@, q, part@),
        ensures
            forall|q: int| from <= q ==> !#[trigger] has_at(of@, q, part@),
        decreases of@.len() - at,
    ))]
    loop {
        if is_at(of, at, part) {
            return Some(at);
        }
        if at == of.len() {
            break;
        }
        at += 1;
    }
    None
}

#[cfg(verus_keep_ghost)]
verus! {

/// Whether a `KEEP` or a `DROP` of these names and patterns leaves a column of this name.
pub(super) open spec fn is_left_so(
    keep: bool,
    names: Seq<Text>,
    patterns: Seq<Seq<Text>>,
    name: Text,
) -> bool {
    (names.contains(name) || matched_by(patterns, name)) == keep
}

/// The columns that the query knows after a `KEEP` or a `DROP` that the engine is asked of.
pub(super) open spec fn columns_left(
    cols: super::meaning::Columns,
    keep: bool,
    names: Seq<Text>,
    patterns: Seq<Seq<Text>>,
) -> super::meaning::Columns {
    super::meaning::Columns {
        known: cols.known.restrict(
            cols.known.dom().filter(|name: Text| is_left_so(keep, names, patterns, name)),
        ),
        clock: cols.clock && is_left_so(keep, names, patterns, "@timestamp"@),
        ..cols
    }
}

/// A column of the list is known.
pub(super) proof fn lemma_listed_known(list: Seq<(String, Column)>, j: int)
    requires
        0 <= j < list.len(),
    ensures
        known_of(list).contains_key(list[j].0@),
    decreases list.len(),
{
    if j > 0 {
        assert(list.drop_first()[j - 1] == list[j]);
        lemma_listed_known(list.drop_first(), j - 1);
    }
}

/// A column that is known has a place in the list.
pub(super) proof fn lemma_has_place(list: Seq<(String, Column)>, name: Text)
    requires
        known_of(list).contains_key(name),
    ensures
        exists|j: int| 0 <= j < list.len() && (#[trigger] list[j]).0@ == name,
{
    if forall|j: int| 0 <= j < list.len() ==> (#[trigger] list[j]).0@ != name {
        super::fits::lemma_absent(list, name);
    }
}

} // verus!

/// Whether a name is one of these.
#[verus_spec(r =>
    ensures
        r == texts_in(names@).contains(name@),
)]
pub(super) fn has_name(names: &[String], name: &str) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= names@.len(),
            forall|k: int| 0 <= k < i ==> (#[trigger] names@[k])@ != name@,
        decreases names@.len() - i,
    ))]
    while i < names.len() {
        if names[i].as_str() == name {
            proof! { assert(texts_in(names@)[i as int] == name@); }
            return true;
        }
        i += 1;
    }
    proof! {
        if texts_in(names@).contains(name@) {
            let k = choose|k: int| 0 <= k < names@.len() && texts_in(names@)[k] == name@;
            assert(names@[k]@ == name@);
        }
    }
    false
}

/// The names in order: in which order a module lists them says nothing.
// unproved(library): vstd has no specification of `sort_unstable`
#[verus_verify(external_body)]
#[verus_spec(r =>
    ensures
        texts_in(r@).to_set() == texts_in(names@).to_set(),
)]
pub(super) fn in_order(mut names: Vec<String>) -> Vec<String> {
    names.sort_unstable();
    names
}

#[verus_verify]
impl Lower<'_> {
    /// Whether a name fits a pattern: the texts between its stars, each at the first
    /// place it has after the one before it, and the last at the end.
    #[verus_spec(r =>
        ensures
            r == fits_pieces(texts_in(pattern@), name@),
    )]
    pub(super) fn fits(name: &str, pattern: &[String]) -> bool {
        proof_decl! { let ghost pieces = texts_in(pattern@); }
        if pattern.is_empty() {
            return false;
        }
        let whole = chars_of(name);
        let first = chars_of(&pattern[0]);
        proof! { assert(pieces[0] == first@); }
        if !is_at(&whole, 0, &first) {
            proof! {
                if first@.len() <= name@.len() {
                    assert(name@.take(first@.len() as int) =~= name@.subrange(0, first@.len() as int));
                }
                assert(name@ == first@ ==> name@.subrange(0, first@.len() as int) =~= first@);
            }
            return false;
        }
        proof! { assert(name@.take(first@.len() as int) =~= name@.subrange(0, first@.len() as int)); }
        if pattern.len() == 1 {
            proof! {
                if name@.len() == first@.len() {
                    assert(name@.take(name@.len() as int) =~= name@);
                }
            }
            return whole.len() == first.len();
        }
        let len = whole.len();
        let mut at = first.len();
        let mut i = 1;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                1 <= i < pattern@.len(),
                at <= name@.len(),
                len == whole@.len(),
                name@ == whole@,
                pieces == texts_in(pattern@),
                fits_pieces(pieces, name@) == later(pieces, i as int, name@, at as int),
            decreases pattern@.len() - i,
        ))]
        while i + 1 < pattern.len() {
            let piece = chars_of(&pattern[i]);
            proof! { assert(pieces[i as int] == piece@); }
            match first_at(&whole, at, &piece) {
                Some(found) => {
                    proof! { lemma_first_piece(pieces, i as int, name@, at as int, found as int); }
                    at = found + piece.len();
                }
                None => {
                    proof! { lemma_no_piece(pieces, i as int, name@, at as int); }
                    return false;
                }
            }
            i += 1;
        }
        let last = chars_of(&pattern[i]);
        proof! {
            assert(pieces.last() == last@);
            lemma_last_piece(pieces, name@, at as int);
        }
        last.len() <= len - at && is_at(&whole, len - last.len(), &last)
    }

    /// Whether one of some patterns takes a name.
    #[verus_spec(r =>
        ensures
            r == matched_by(texts_of(patterns@), name@),
    )]
    fn any_fits(name: &str, patterns: &[Vec<String>]) -> bool {
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= patterns@.len(),
                forall|k: int| 0 <= k < i ==> !fits_pieces(#[trigger] texts_of(patterns@)[k], name@),
            decreases patterns@.len() - i,
        ))]
        while i < patterns.len() {
            proof! { assert(texts_of(patterns@)[i as int] == texts_in(patterns@[i as int]@)); }
            if Self::fits(name, &patterns[i]) {
                return true;
            }
            i += 1;
        }
        false
    }

    /// The names and the patterns a command lists, a pattern as the texts between its stars;
    /// `None` where one has a parameter.
    #[verus_spec(r =>
        ensures
            match r {
                Some((names, patterns)) => lists(of@, names@, patterns@),
                None => !all_read(of@),
            },
    )]
    pub(super) fn patterns(of: &[Pattern]) -> Option<(Vec<String>, Vec<Vec<String>>)> {
        let mut names: Vec<String> = Vec::new();
        let mut patterns: Vec<Vec<String>> = Vec::new();
        let mut i = 0;
        proof! { lemma_lists_start(of@, names@, patterns@); }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= of@.len(),
                lists(of@.take(i as int), names@, patterns@),
            decreases of@.len() - i,
        ))]
        while i < of.len() {
            let one = &of[i];
            proof_decl! { let ghost (had, before) = (names@, patterns@); }
            one.name.as_ref()?;
            if one.pieces.len() > 1 {
                patterns.push(one.pieces.clone());
            } else if one.pieces.len() == 1 {
                names.push(one.pieces[0].clone());
            }
            proof! {
                assert(patterns@.len() == before.len() + 1 ==> patterns@.drop_last() =~= before);
                assert(names@.len() == had.len() + 1 ==> names@.drop_last() =~= had);
                if one.pieces@.len() > 1 {
                    assert(texts_in(patterns@.last()@) =~= texts_in(one.pieces@));
                }
            }
            proof! { lemma_lists_one(of@, i as int, had, before, names@, patterns@); }
            i += 1;
        }
        proof! { assert(of@.take(of@.len() as int) =~= of@); }
        Some((names, patterns))
    }

    /// A command that lists its columns in a way that no module can say: the engine is
    /// asked of the whole of it.
    #[verus_spec(r =>
        ensures
            keeps(*old(self), *final(self)),
            asks_whole(old(self).text@, plan.formal(), called@, of@.map_values(|one: Pattern| one.at), BoxRows::Each, r.formal()),
    )]
    fn columns_boxed(&mut self, plan: Plan, at: ByteSpan, called: &str, of: &[Pattern]) -> Plan {
        self.whole_boxed(plan, at, called, &places_of_patterns(of), BoxRows::Each)
    }

    /// After a `KEEP` or a `DROP` that the engine is asked of, the columns that the query
    /// knows and the command leaves, and whether `@timestamp` is one of them. A column that
    /// is gone would else be written again at the end, over what the engine answers.
    #[verus_spec(r =>
        ensures
            final(self).text@ == old(self).text@,
            final(self).aggs == old(self).aggs,
            final(self).s == old(self).s,
            final(self).names == old(self).names,
            final(self).carried == old(self).carried,
            final(self).last_cut == old(self).last_cut && final(self).env.series == old(self).env.series,
            cols_of(final(self).env) == columns_left(cols_of(old(self).env), keep, texts_in(names@), texts_of(patterns@)),
    )]
    fn leave(&mut self, keep: bool, names: &[String], patterns: &[Vec<String>]) {
        proof_decl! {
            let ghost (listed, pieces) = (texts_in(names@), texts_of(patterns@));
            let ghost before = cols_of(self.env);
            let ghost whole = self.env.columns.0@;
        }
        let clock = has_name(names, "@timestamp") || Self::any_fits("@timestamp", patterns);
        self.env.clock = self.env.clock && clock == keep;
        let mut gone: Vec<String> = Vec::new();
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= self.env.columns.0@.len(),
                listed == texts_in(names@),
                pieces == texts_of(patterns@),
                forall|j: int| 0 <= j < gone@.len() ==> !is_left_so(keep, listed, pieces, (#[trigger] gone@[j])@),
                forall|j: int| 0 <= j < i && !is_left_so(keep, listed, pieces, (#[trigger] self.env.columns.0@[j]).0@)
                    ==> texts_in(gone@).contains(self.env.columns.0@[j].0@),
            decreases self.env.columns.0@.len() - i,
        ))]
        while i < self.env.columns.0.len() {
            let name = self.env.columns.0[i].0.as_str();
            proof_decl! { let ghost had = gone@; }
            if (has_name(names, name) || Self::any_fits(name, patterns)) != keep {
                gone.push(name.to_owned());
                proof! { assert(texts_in(gone@) =~= texts_in(had).push(name@)); }
            }
            proof! {
                assert forall|one: Text| #[trigger] texts_in(had).contains(one) implies texts_in(gone@).contains(one) by {
                    let k = texts_in(had).index_of(one);
                    assert(texts_in(gone@)[k] == one);
                }
                if !is_left_so(keep, listed, pieces, name@) {
                    assert(texts_in(gone@)[had.len() as int] == name@);
                }
            }
            i += 1;
        }
        let mut k = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                k <= gone@.len(),
                forall|name: Text| #[trigger] known_of(self.env.columns.0@).contains_key(name)
                    <==> before.known.contains_key(name) && !texts_in(gone@.take(k as int)).contains(name),
                forall|name: Text| known_of(self.env.columns.0@).contains_key(name)
                    ==> #[trigger] known_of(self.env.columns.0@)[name] == before.known[name],
            decreases gone@.len() - k,
        ))]
        while k < gone.len() {
            self.env.columns.remove(&gone[k]);
            proof! {
                let (less, one) = (gone@.take(k as int), gone@[k as int]);
                assert(gone@.take(k + 1) =~= less.push(one));
                lemma_name_more(less, one);
            }
            k += 1;
        }
        proof! {
            assert(gone@.take(k as int) =~= gone@);
            let after = columns_left(before, keep, listed, pieces);
            assert forall|name: Text| #[trigger] known_of(self.env.columns.0@).contains_key(name)
                <==> after.known.contains_key(name) by {
                if before.known.contains_key(name) && !is_left_so(keep, listed, pieces, name) {
                    lemma_has_place(whole, name);
                }
                if texts_in(gone@).contains(name) {
                    let j = texts_in(gone@).index_of(name);
                    assert(gone@[j]@ == name);
                }
            }
            assert(known_of(self.env.columns.0@) =~= after.known);
        }
    }

    /// The names that a `KEEP` leaves with a column that the query knows: those it lists,
    /// and those it has that a pattern takes. Each is there once.
    #[verus_spec(r =>
        ensures
            forall|name: Text| #[trigger] texts_in(r@).contains(name) <==> stays_named(cols_of(*env), names@, patterns@, name),
    )]
    fn kept_names(env: &Env, names: &[String], patterns: &[Vec<String>]) -> Vec<String> {
        let mut all: Vec<String> = Vec::with_capacity(names.len());
        proof_decl! { let ghost cols = cols_of(*env); }
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= names@.len(),
                forall|name: Text| #[trigger] texts_in(all@).contains(name) <==> texts_in(names@.take(i as int)).contains(name),
            decreases names@.len() - i,
        ))]
        while i < names.len() {
            proof_decl! { let ghost had = all@; }
            proof! { lemma_name_more(names@.take(i as int), names@[i as int]); }
            proof! { assert(names@.take(i + 1) =~= names@.take(i as int).push(names@[i as int])); }
            if !has_name(&all, &names[i]) {
                let one = names[i].clone();
                proof! { lemma_name_more(had, one); }
                all.push(one);
            }
            i += 1;
        }
        proof! {
            assert(names@.take(i as int) =~= names@);
            assert(known_of(env.columns.0@.take(0)) == Map::<Text, meaning::Column>::empty());
        }
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= env.columns.0@.len(),
                forall|name: Text| #[trigger] texts_in(all@).contains(name) <==> texts_in(names@).contains(name)
                    || known_of(env.columns.0@.take(i as int)).contains_key(name) && matched_by(texts_of(patterns@), name),
            decreases env.columns.0@.len() - i,
        ))]
        while i < env.columns.0.len() {
            proof_decl! { let ghost had = all@; }
            let name = &env.columns.0[i].0;
            proof! {
                let list = env.columns.0@;
                assert(list.take(i + 1) =~= list.take(i as int).push(list[i as int]));
                lemma_known_more(list.take(i as int), list[i as int]);
            }
            if Self::any_fits(name, patterns) && !has_name(&all, name) {
                let one = name.clone();
                proof! { lemma_name_more(had, one); }
                all.push(one);
            }
            i += 1;
        }
        proof! {
            assert(env.columns.0@.take(i as int) =~= env.columns.0@);
            reveal_strlit("@timestamp");
        }
        if env.clock && Self::any_fits("@timestamp", patterns) && !has_name(&all, "@timestamp") {
            let one = "@timestamp".to_owned();
            proof! { lemma_name_more(all@, one); }
            all.push(one);
        }
        all
    }

    /// `KEEP`: each row with the columns that a pattern takes, each stored under its own
    /// name from here on, and the keys of the last sort.
    ///
    /// For every table that its input may give, it gives what
    /// [`stages::project_command`] says.
    #[expect(clippy::too_many_lines, reason = "most of them are its proof")]
    #[verus_spec(r =>
        ensures
            final(self).text@ == old(self).text@,
            old(self).aggs is None ==> final(self).last_cut == old(self).last_cut,
            final(self).aggs is None <==> old(self).aggs is None,
            extends(*old(self), *final(self)),
            all_read(of@) && (old(self).env.open ==> says_all(of@)) ==> {
                &&& final(self).carried == old(self).carried
                &&& final(self).last_cut == old(self).last_cut && final(self).env.series == old(self).env.series
                &&& kept_pinned(cols_of(old(self).env), piece_texts(of@), cols_of(final(self).env))
                &&& forall|h: How, series: bool, by: Turns, may: spec_fn(Flow) -> bool|
                    #![trigger gives(plan.formal(), h, cols_of(old(self).env), series, turned(by, may))]
                    gives(plan.formal(), h, cols_of(old(self).env), series, turned(by, may))
                        && tidy(plan.formal(), h, cols_of(old(self).env)) && carries(texts_in(old(self).carried@), by)
                        ==> gives(
                            r.formal(),
                            h,
                            cols_of(final(self).env),
                            series,
                            turned(by, then(may, standing(project_step(of@, true)))),
                        ) && tidy(r.formal(), h, cols_of(final(self).env))
            },
    )]
    pub(super) fn keep_columns(&mut self, plan: Plan, at: ByteSpan, of: &[Pattern]) -> Plan {
        proof_decl! {
            let ghost cols = cols_of(self.env);
            let ghost input = plan.formal();
            let ghost pieces = piece_texts(of@);
            let ghost carried = texts_in(self.carried@);
        }
        let Some((names, patterns)) = Self::patterns(of) else {
            return self.columns_boxed(plan, at, "keep", of);
        };
        let every = has_every(&patterns);
        if self.env.open && !every && !is_sayable(&patterns) {
            proof! {
                if says_all(of@) {
                    lemma_said(of@, names@, patterns@);
                }
            }
            let r = self.columns_boxed(plan, at, "keep", of);
            self.leave(true, &names, &patterns);
            return r;
        }
        let all = in_order(Self::kept_names(&self.env, &names, &patterns));
        proof! {
            assert forall|name: Text| #[trigger] texts_in(all@).contains(name)
                <==> stays_named(cols, names@, patterns@, name) by {
                assert(texts_in(all@).to_set().contains(name) == texts_in(all@).contains(name));
            }
        }
        let mut set: Vec<(String, Term)> = Vec::new();
        let mut keep: Vec<String> = Vec::new();
        let mut shown = Columns(Vec::new());
        proof_decl! { let ghost mut moves: Moves = Seq::empty(); }
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= all@.len(),
                cols == cols_of(self.env),
                sets_say(set@, moves),
                keeps_named(cols, all@.take(i as int), moves, keep@, known_of(shown.0@)),
            decreases all@.len() - i,
        ))]
        while i < all.len() {
            let name = &all[i];
            let column = self.env.column(name);
            let own = stored(name);
            proof_decl! { let ghost (had, kept, seen_in) = (moves, keep@, known_of(shown.0@)); }
            shown.insert(name.clone(), Column::made(name, column.ty, column.one));
            if column.stored.as_str() == own.as_str() {
                keep.push(column.stored);
            } else {
                proof! { moves = moves.push((own@, column.stored@)); }
                set.push((own, Term::field(&column.stored, None)));
            }
            proof! {
                assert(all@.take(i + 1) =~= all@.take(i as int).push(all@[i as int]));
                lemma_keeps_one(cols, all@.take(i as int), all@[i as int], had, kept, seen_in, moves, keep@, known_of(shown.0@));
            }
            i += 1;
        }
        proof! { assert(all@.take(i as int) =~= all@); }
        let open = self.env.open && !patterns.is_empty();
        self.env.open = open;
        self.env.clock = false;
        self.env.columns = shown;
        proof_decl! {
            let ghost after = cols_of(self.env);
            let ghost own_keep = keep@;
        }
        proof! { lemma_named_kept(cols, of@, names@, patterns@, all@, moves, keep@, after); }
        if every && open {
            if set.is_empty() && !plan_is_at(&plan) {
                proof! {
                    lemma_kept_same(cols, of@, names@, patterns@, all@, moves, keep@, after.known, carried);
                    assert forall|h: How| #[trigger] remakes(input, input, h, same_row()) by {
                        lemma_same_remakes(input, h);
                    }
                    lemma_keep_plain(cols, after, input, input, of@, same_row(), carried);
                }
                return plan;
            }
            proof_decl! { let ghost given = set@; }
            let r = plan.map(set);
            proof! { lemma_keep_every(cols, after, input, r.formal(), of@, names@, patterns@, all@, given, moves, own_keep, carried); }
            return r;
        }
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= self.carried@.len(),
                keep@ =~= own_keep + keep@.skip(own_keep.len() as int),
                keep@.len() == own_keep.len() + i,
                texts_in(keep@) =~= texts_in(own_keep) + texts_in(self.carried@).take(i as int),
            decreases self.carried@.len() - i,
        ))]
        while i < self.carried.len() {
            proof_decl! { let ghost had = keep@; }
            keep.push(self.carried[i].clone());
            proof! {
                let all = texts_in(self.carried@);
                assert(all.take(i + 1) =~= all.take(i as int).push(all[i as int]));
                assert(texts_in(keep@) =~= texts_in(had).push(all[i as int]));
            }
            i += 1;
        }
        proof_decl! { let ghost (last, given) = (keep@, set@); }
        proof! { assert(texts_in(last) =~= texts_in(own_keep) + carried); }
        let node = plan.project(set, keep);
        proof_decl! { let ghost base = node.formal(); }
        if open {
            let like = like(&patterns);
            let r = node.with("keep_like", names_of(&like));
            proof! { lemma_keep_node(cols, after, input, base, r.formal(), of@, names@, patterns@, all@, given, moves, own_keep, last, like@, carried); }
            return r;
        }
        proof! { lemma_keep_node(cols, after, input, base, base, of@, names@, patterns@, all@, given, moves, own_keep, last, Seq::empty(), carried); }
        node
    }

    /// `DROP`: each row without the columns that a pattern takes.
    ///
    /// For every table that its input may give, it gives what
    /// [`stages::project_command`] says, with the columns that are left where they were.
    /// The premise `tidy` says what a table of Elasticsearch is.
    #[expect(clippy::too_many_lines, reason = "most of them are its proof")]
    #[verus_spec(r =>
        ensures
            final(self).text@ == old(self).text@,
            old(self).aggs is None ==> final(self).last_cut == old(self).last_cut,
            final(self).aggs is None <==> old(self).aggs is None,
            extends(*old(self), *final(self)),
            all_read(of@) && (old(self).env.open ==> says_all(of@)) ==> {
                &&& final(self).carried == old(self).carried
                &&& final(self).last_cut == old(self).last_cut && final(self).env.series == old(self).env.series
                &&& cols_of(final(self).env) == projected_columns(cols_of(old(self).env), piece_texts(of@), false)
                &&& forall|h: How, series: bool, by: Turns, may: spec_fn(Flow) -> bool|
                    #![trigger gives(plan.formal(), h, cols_of(old(self).env), series, turned(by, may))]
                    gives(plan.formal(), h, cols_of(old(self).env), series, turned(by, may))
                        && tidy(plan.formal(), h, cols_of(old(self).env)) && named_turns(by)
                        ==> gives(
                            r.formal(),
                            h,
                            cols_of(final(self).env),
                            series,
                            turned(by, then(may, standing(project_step(of@, false)))),
                        ) && tidy(r.formal(), h, cols_of(final(self).env))
                &&& forall|h: How, series: bool, may: spec_fn(Flow) -> bool|
                    #![trigger gives(plan.formal(), h, cols_of(old(self).env), series, may)]
                    gives(plan.formal(), h, cols_of(old(self).env), series, may)
                        && tidy(plan.formal(), h, cols_of(old(self).env))
                        ==> gives(r.formal(), h, cols_of(final(self).env), series, then(may, dropped_step(of@)))
            },
    )]
    pub(super) fn drop_columns(&mut self, plan: Plan, at: ByteSpan, of: &[Pattern]) -> Plan {
        proof_decl! {
            let ghost before = *self;
            let ghost cols = cols_of(self.env);
            let ghost input = plan.formal();
            let ghost pieces = piece_texts(of@);
        }
        let Some((names, patterns)) = Self::patterns(of) else {
            return self.columns_boxed(plan, at, "drop", of);
        };
        if self.env.open && !is_sayable(&patterns) {
            proof! {
                if says_all(of@) {
                    lemma_said(of@, names@, patterns@);
                }
            }
            let r = self.columns_boxed(plan, at, "drop", of);
            self.leave(false, &names, &patterns);
            return r;
        }
        let mut drop: Vec<String> = Vec::with_capacity(names.len());
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= names@.len(),
                drop@.len() == i,
                forall|k: int| 0 <= k < i ==> (#[trigger] drop@[k])@ == doubled(names@[k]@),
            decreases names@.len() - i,
        ))]
        while i < names.len() {
            drop.push(stored(&names[i]));
            i += 1;
        }
        proof! {
            assert(known_of(self.env.columns.0@.take(0)) == Map::<Text, meaning::Column>::empty());
            assert forall|k: int| 0 <= k < names@.len() implies texts_in(drop@).contains(
                doubled((#[trigger] names@[k])@),
            ) by {
                assert(texts_in(drop@)[k] == doubled(names@[k]@));
            }
            lemma_told(of@, names@, patterns@, drop@);
            assert(dropped(cols, pieces, known_of(self.env.columns.0@.take(0)), names@, drop@));
        }
        let mut left = Columns(Vec::new());
        let mut i = 0;
        proof! {
            assert(left.0@.len() == 0);
            assert(known_of(left.0@) =~= spared(known_of(self.env.columns.0@.take(0)), pieces));
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= self.env.columns.0@.len(),
                *self == before,
                lists(of@, names@, patterns@),
                pieces == piece_texts(of@),
                known_of(left.0@) == spared(known_of(self.env.columns.0@.take(i as int)), pieces),
                dropped(cols, pieces, known_of(self.env.columns.0@.take(i as int)), names@, drop@),
            decreases self.env.columns.0@.len() - i,
        ))]
        while i < self.env.columns.0.len() {
            proof_decl! { let ghost (had, gone) = (known_of(self.env.columns.0@.take(i as int)), drop@); }
            let (name, column) = &self.env.columns.0[i];
            proof_decl! { let ghost one = column_of(*column); }
            proof! {
                let all = self.env.columns.0@;
                assert(all.take(i + 1) =~= all.take(i as int).push(all[i as int]));
                lemma_known_more(all.take(i as int), all[i as int]);
            }
            if has_name(&names, name) || Self::any_fits(name, &patterns) {
                let own = stored(name);
                let more = column.stored.as_str() == own.as_str() && !has_name(&drop, &own);
                if more {
                    drop.push(own);
                }
                proof! {
                    assert(more ==> drop@.drop_last() =~= gone);
                    lemma_dropped_one(cols, pieces, had, names@, gone, drop@, name@, one, more);
                    assert(spared(had.insert(name@, one), pieces) =~= spared(had, pieces));
                }
            } else {
                let more = left.get(name).is_none();
                if more {
                    left.insert(
                        name.clone(),
                        Column {
                            stored: column.stored.clone(),
                            ty: column.ty,
                            one: column.one,
                        },
                    );
                }
                proof! {
                    lemma_dropped_one(cols, pieces, had, names@, gone, drop@, name@, one, false);
                    assert(spared(had, pieces).contains_key(name@) == had.contains_key(name@));
                    assert(spared(had.insert(name@, one), pieces) =~= spared(had, pieces).insert(name@, one));
                }
            }
            i += 1;
        }
        proof! { assert(self.env.columns.0@.take(i as int) =~= self.env.columns.0@); }
        proof! { reveal_strlit("@timestamp"); }
        let stamped = has_name(&names, "@timestamp") || Self::any_fits("@timestamp", &patterns);
        if stamped {
            self.env.clock = false;
        }
        self.env.columns = left;
        proof! {
            assert(cols_of(self.env).known =~= projected_columns(cols, pieces, false).known);
            assert(cols_of(self.env) == projected_columns(cols, pieces, false));
        }
        proof_decl! { let ghost gone = drop@; }
        let drop = in_order(drop);
        proof_decl! { let ghost last = drop@; }
        proof! {
            if says_all(of@) {
                lemma_said(of@, names@, patterns@);
            }
        }
        let node = plan.without(drop);
        proof_decl! { let ghost base = node.formal(); }
        if self.env.open && !patterns.is_empty() {
            let like = like(&patterns);
            let r = node.with("drop_like", names_of(&like));
            proof! {
                lemma_drops(cols, of@, names@, patterns@, gone, last, like@);
                lemma_drop_node(cols, input, base, r.formal(), of@, last, like@);
            }
            return r;
        }
        proof! {
            lemma_drops(cols, of@, names@, patterns@, gone, last, Seq::empty());
            lemma_drop_node(cols, input, base, base, of@, last, Seq::empty());
        }
        node
    }

    /// A `RENAME` of which a clause is not read: the engine is asked of the whole of it.
    #[verus_spec(r =>
        ensures
            keeps(*old(self), *final(self)),
            asks_whole(old(self).text@, plan.formal(), "rename"@, clauses@.map_values(|one: Rename| one.at), BoxRows::Any, r.formal()),
    )]
    fn rename_boxed(&mut self, plan: Plan, at: ByteSpan, clauses: &[Rename]) -> Plan {
        self.whole_boxed(
            plan,
            at,
            "rename",
            &places_of_clauses(clauses),
            BoxRows::Any,
        )
    }

    /// `RENAME`: one `map` that moves every column at once.
    ///
    /// For every table that its input may give, it gives what [`stages::renamed_by`]
    /// says, where each clause names a column that is still there: Elasticsearch refuses
    /// any other query.
    #[expect(clippy::too_many_lines, reason = "most of them are its proof")]
    #[verus_spec(r =>
        ensures
            final(self).text@ == old(self).text@,
            old(self).aggs is None ==> final(self).last_cut == old(self).last_cut,
            final(self).aggs is None <==> old(self).aggs is None,
            final(self).s == old(self).s && final(self).names == old(self).names || keeps(
                *old(self),
                *final(self),
            ),
            all_named(clauses@) && all_there(stages_clauses(clauses@)) ==> {
                &&& final(self).carried == old(self).carried
                &&& final(self).last_cut == old(self).last_cut && final(self).env.series == old(self).env.series
                &&& renamed_pinned(stages_clauses(clauses@), cols_of(old(self).env), cols_of(final(self).env))
                &&& forall|h: How, series: bool, by: Turns, may: spec_fn(Flow) -> bool|
                    #![trigger gives(plan.formal(), h, cols_of(old(self).env), series, turned(by, may))]
                    gives(plan.formal(), h, cols_of(old(self).env), series, turned(by, may))
                        && tidy(plan.formal(), h, cols_of(old(self).env)) && named_turns(by)
                        ==> gives(
                            r.formal(),
                            h,
                            cols_of(final(self).env),
                            series,
                            turned(by, then(may, standing(rename_step(stages_clauses(clauses@))))),
                        ) && tidy(r.formal(), h, cols_of(final(self).env))
            },
    )]
    pub(super) fn rename(&mut self, plan: Plan, at: ByteSpan, clauses: &[Rename]) -> Plan {
        proof_decl! {
            let ghost before = *self;
            let ghost cols = cols_of(self.env);
            let ghost input = plan.formal();
            let ghost all = stages_clauses(clauses@);
        }
        let mut n = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                n <= clauses@.len(),
                *self == before,
                before == *old(self),
                forall|k: int| 0 <= k < n ==> (#[trigger] clauses@[k]).names is Some,
            decreases clauses@.len() - n,
        ))]
        while n < clauses.len() {
            if clauses[n].names.is_none() {
                return self.rename_boxed(plan, at, clauses);
            }
            n += 1;
        }
        let mut drop: Vec<String> = Vec::new();
        let mut now: Vec<(String, Column)> = Vec::new();
        let mut n = 0;
        proof! { lemma_moving_start(cols, now@, drop@); assert(all.take(0) =~= Seq::empty()); }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                n <= clauses@.len(),
                before == *old(self),
                forall|k: int| 0 <= k < clauses@.len() ==> (#[trigger] clauses@[k]).names is Some,
                all == stages_clauses(clauses@),
                self.text == before.text,
                self.aggs == before.aggs,
                self.s == before.s,
                self.carried == before.carried,
                self.last_cut == before.last_cut && self.env.series == before.env.series,
                all_there(all.take(n as int)) ==> moving(all.take(n as int), cols, now@, drop@, cols_of(self.env)),
                names_now(now@).no_duplicates(),
                names_now(now@).to_set() =~= now_names(all.take(n as int)),
                cols_of(self.env).clock == (cols.clock && forall|k: int|
                    0 <= k < n ==> (#[trigger] all[k]).0 != "@timestamp"@),
            decreases clauses@.len() - n,
        ))]
        while n < clauses.len() {
            proof_decl! {
                let ghost (had, gone, held) = (now@, drop@, cols_of(self.env));
            }
            if let Some((old, new)) = &clauses[n].names {
                let from = match place_of(&now, old) {
                    Some(at) => now.remove(at).1,
                    None => self.env.column(old),
                };
                proof_decl! { let ghost (rest, given) = (now@, column_of(from)); }
                proof! { lemma_taken_away(had, rest, old@); }
                drop.push(stored(old));
                proof! { reveal_strlit("@timestamp"); }
                if old.as_str() == "@timestamp" {
                    self.env.clock = false;
                }
                self.env.columns.remove(old);
                if let Some(at) = place_of(&now, new) {
                    now.remove(at);
                }
                proof! { lemma_taken_away(rest, now@, new@); }
                proof_decl! { let ghost mid = now@; }
                now.push((new.clone(), from));
                proof! {
                    assert(all.take(n + 1) =~= all.take(n as int).push(all[n as int]));
                    assert(all[n as int] == (old@, new@));
                    lemma_now_names(had, rest, mid, now@, old@, new@);
                    assert(all.take(n + 1).drop_last() =~= all.take(n as int));
                    if all_there(all.take(n + 1)) {
                        lemma_there_before(all, n as int);
                        lemma_moving_one(
                            all.take(n as int), (old@, new@), cols, had, gone, held, rest, given, mid, now@,
                            drop@, cols_of(self.env),
                        );
                    }
                }
            }
            n += 1;
        }
        proof! { assert(all.take(n as int) =~= all); }
        proof_decl! { let ghost held = cols_of(self.env); }
        let mut set: Vec<(String, Term)> = Vec::new();
        proof_decl! { let ghost mut moves: Moves = Seq::empty(); }
        let mut n = 0;
        proof! { assert(now@.take(0) =~= Seq::empty()); }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                n <= now@.len(),
                self.text == before.text,
                self.aggs == before.aggs,
                self.s == before.s,
                self.carried == before.carried,
                self.last_cut == before.last_cut && self.env.series == before.env.series,
                cols_of(self.env) == (meaning::Columns { known: cols_of(self.env).known, ..held }),
                sets_say(set@, moves),
                moves =~= Seq::new(n as nat, |k: int| (doubled(now@[k].0@), now@[k].1.stored@)),
                set@.len() == n,
                known_set(now@.take(n as int), held.known, cols_of(self.env).known),
            decreases now@.len() - n,
        ))]
        while n < now.len() {
            let (name, from) = &now[n];
            proof_decl! { let ghost known = cols_of(self.env).known; }
            set.push((stored(name), Term::field(&from.stored, None)));
            self.env
                .columns
                .insert(name.clone(), Column::made(name, from.ty, from.one));
            proof! {
                moves = moves.push((doubled(name@), from.stored@));
                assert(now@.take(n + 1) =~= now@.take(n as int).push(now@[n as int]));
                lemma_known_set(now@.take(n as int), now@[n as int], held.known, known, cols_of(self.env).known);
            }
            n += 1;
        }
        proof! { assert(now@.take(n as int) =~= now@); }
        let mut left: Vec<String> = Vec::new();
        let mut n = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                n <= drop@.len(),
                forall|s: Text| #[trigger] texts_in(left@).contains(s) <==> texts_in(drop@.take(n as int)).contains(s)
                    && !sets_name(set@, s),
            decreases drop@.len() - n,
        ))]
        while n < drop.len() {
            proof! {
                assert(drop@.take(n + 1) =~= drop@.take(n as int).push(drop@[n as int]));
                lemma_name_more(drop@.take(n as int), drop@[n as int]);
            }
            if !is_set(&set, &drop[n]) && !has_name(&left, &drop[n]) {
                let one = drop[n].clone();
                proof! { lemma_name_more(left@, one); }
                left.push(one);
            }
            n += 1;
        }
        proof! { assert(drop@.take(n as int) =~= drop@); }
        proof_decl! { let ghost (given, some) = (set@, left@); }
        let left = in_order(left);
        proof_decl! { let ghost last = left@; }
        let node = plan.map(set);
        proof_decl! { let ghost base = node.formal(); }
        let r = node.with("drop", names_of(&left));
        proof! {
            if all_there(all) {
                assert forall|s: Text| #[trigger] texts_in(last).contains(s) <==> texts_in(drop@).contains(s) && !sets_name(given, s) by {
                    lemma_in_set(texts_in(last), texts_in(some), s);
                }
                lemma_moved_say(all, cols, now@, drop@, held, given, moves, last, cols_of(self.env));
                lemma_renamed_pinned(all, cols, now@, drop@, held, cols_of(self.env));
                lemma_rename_node(all, cols, cols_of(self.env), input, base, r.formal(), given, moves, last);
            }
        }
        r
    }
}

verus! {

/// Whether a module can say each of the patterns of a command: [`sayable`], but where
/// the query knows all its columns.
pub(super) open spec fn says_all(of: Seq<Pattern>) -> bool {
    forall|i: int|
        0 <= i < of.len() && (#[trigger] piece_texts(of)[i]).len() > 1 ==> sayable(
            piece_texts(of)[i],
        )
}

/// The columns that no pattern takes.
pub(super) open spec fn spared(known: Map<Text, meaning::Column>, of: Seq<Seq<Text>>) -> Map<
    Text,
    meaning::Column,
> {
    known.restrict(known.dom().filter(|n: Text| !matched_by(of, n)))
}

/// Whether each column to drop is that of a name that a pattern takes.
#[verifier::opaque]
pub(super) open spec fn told(of: Seq<Seq<Text>>, drop: Seq<String>) -> bool {
    forall|k: int| 0 <= k < drop.len() ==> is_taken(of, (#[trigger] drop[k])@)
}

/// Whether a module's name is that of a name that a pattern takes.
pub(super) open spec fn is_taken(of: Seq<Seq<Text>>, s: Text) -> bool {
    exists|name: Text| matched_by(of, name) && s == #[trigger] doubled(name)
}

/// The names a command lists are names that it takes.
proof fn lemma_told(
    of: Seq<Pattern>,
    names: Seq<String>,
    patterns: Seq<Vec<String>>,
    drop: Seq<String>,
)
    requires
        lists(of, names, patterns),
        drop.len() == names.len(),
        forall|k: int| 0 <= k < drop.len() ==> (#[trigger] drop[k])@ == doubled(names[k]@),
    ensures
        told(piece_texts(of), drop),
{
    reveal(told);
    let pieces = piece_texts(of);
    assert forall|k: int| 0 <= k < drop.len() implies is_taken(pieces, (#[trigger] drop[k])@) by {
        let name = names[k]@;
        assert(texts_in(names)[k] == name);
        assert(texts_in(names).contains(name));
        assert(matched_by(pieces, name) && drop[k]@ == doubled(name));
    }
}

/// Whether the columns to drop are those of the names, and of the known columns that a
/// pattern takes and that are stored under their own names; and no other.
pub(super) open spec fn dropped(
    cols: meaning::Columns,
    of: Seq<Seq<Text>>,
    known: Map<Text, meaning::Column>,
    names: Seq<String>,
    drop: Seq<String>,
) -> bool {
    &&& told(of, drop)
    &&& forall|k: int|
        0 <= k < names.len() ==> texts_in(drop).contains(doubled((#[trigger] names[k])@))
    &&& forall|name: Text| #[trigger]
        known.contains_key(name) && matched_by(of, name) && known[name].stored == doubled(name)
            ==> texts_in(drop).contains(doubled(name))
}

/// One more column to drop.
proof fn lemma_dropped_one(
    cols: meaning::Columns,
    of: Seq<Seq<Text>>,
    known: Map<Text, meaning::Column>,
    names: Seq<String>,
    drop: Seq<String>,
    after: Seq<String>,
    name: Text,
    column: meaning::Column,
    more: bool,
)
    requires
        dropped(cols, of, known, names, drop),
        more ==> matched_by(of, name) && after.len() == drop.len() + 1 && after.last()@ == doubled(
            name,
        ) && after.drop_last() == drop,
        !more ==> after == drop,
        matched_by(of, name) && column.stored == doubled(name) ==> more || texts_in(drop).contains(
            doubled(name),
        ),
    ensures
        dropped(cols, of, known, names, after),
        dropped(cols, of, known.insert(name, column), names, after),
{
    let (a, b) = (texts_in(drop), texts_in(after));
    assert forall|s: Text| a.contains(s) implies b.contains(s) by {
        let k = choose|k: int| 0 <= k < a.len() && a[k] == s;
        assert(after[k] == drop[k]) by {
            if more {
                assert(after.drop_last()[k] == after[k]);
            }
        }
        assert(b[k] == s);
    }
    if more {
        assert(b[after.len() - 1] == doubled(name));
        assert(b.contains(doubled(name)));
    }
    reveal(told);
    assert forall|k: int| 0 <= k < after.len() implies is_taken(of, (#[trigger] after[k])@) by {
        if k < drop.len() {
            assert(after[k] == drop[k]) by {
                if more {
                    assert(after.drop_last()[k] == after[k]);
                }
            }
        } else {
            assert(after[k]@ == doubled(name));
        }
    }
    let all = known.insert(name, column);
    assert forall|n: Text| #[trigger]
        all.contains_key(n) && matched_by(of, n) && all[n].stored == doubled(n) implies b.contains(
        doubled(n),
    ) by {
        if n != name {
            assert(known.contains_key(n));
        }
    }
    assert forall|k: int| 0 <= k < names.len() implies b.contains(
        doubled((#[trigger] names[k])@),
    ) by {
        assert(a.contains(doubled(names[k]@)));
    }
    assert(told(of, after)) by {
        reveal(told);
    }
}

proof fn lemma_lists_start(of: Seq<Pattern>, names: Seq<String>, patterns: Seq<Vec<String>>)
    requires
        names.len() == 0,
        patterns.len() == 0,
    ensures
        lists(of.take(0), names, patterns),
{
}

/// One more pattern of a command.
proof fn lemma_lists_one(
    of: Seq<Pattern>,
    i: int,
    names: Seq<String>,
    patterns: Seq<Vec<String>>,
    names_after: Seq<String>,
    patterns_after: Seq<Vec<String>>,
)
    requires
        0 <= i < of.len(),
        lists(of.take(i), names, patterns),
        of[i].name is Some,
        ({
            let pieces = texts_in(of[i].pieces@);
            if pieces.len() > 1 {
                names_after == names && patterns_after.len() == patterns.len() + 1
                    && patterns_after.drop_last() == patterns && texts_in(patterns_after.last()@)
                    == pieces
            } else if pieces.len() == 1 {
                patterns_after == patterns && names_after.len() == names.len() + 1
                    && names_after.drop_last() == names && names_after.last()@ == pieces[0]
            } else {
                names_after == names && patterns_after == patterns
            }
        }),
    ensures
        lists(of.take(i + 1), names_after, patterns_after),
{
    let (a, b) = (piece_texts(of.take(i)), piece_texts(of.take(i + 1)));
    let pieces = texts_in(of[i].pieces@);
    assert(b.len() == a.len() + 1);
    assert(b[i] =~= pieces);
    assert forall|k: int| 0 <= k < i implies #[trigger] b[k] == a[k] by {
        assert(of.take(i + 1)[k] == of.take(i)[k]);
    }
    assert(all_read(of.take(i + 1))) by {
        assert forall|k: int| 0 <= k < i + 1 implies (#[trigger] of.take(
            i + 1,
        )[k]).name is Some by {
            if k < i {
                assert(of.take(i + 1)[k] == of.take(i)[k]);
            }
        }
    }
    let (n, m) = (texts_in(names), texts_in(names_after));
    let (p, q) = (texts_of(patterns), texts_of(patterns_after));
    if pieces.len() == 1 {
        assert(m =~= n.push(pieces[0]));
    }
    if pieces.len() > 1 {
        assert(q =~= p.push(pieces));
    }
    assert forall|name: Text| #[trigger]
        matched_by(b, name) == (m.contains(name) || matched_by(q, name)) by {
        assert(matched_by(b, name) == (matched_by(a, name) || fits_pieces(pieces, name))) by {
            if matched_by(b, name) {
                let k = choose|k: int| 0 <= k < b.len() && fits_pieces(#[trigger] b[k], name);
                if k < i {
                    assert(fits_pieces(a[k], name));
                }
            }
            if matched_by(a, name) {
                let k = choose|k: int| 0 <= k < a.len() && fits_pieces(#[trigger] a[k], name);
                assert(fits_pieces(b[k], name));
            }
            if fits_pieces(pieces, name) {
                assert(fits_pieces(b[i], name));
            }
        }
        if pieces.len() == 1 {
            assert(m[n.len() as int] == pieces[0]);
            if n.contains(name) {
                let k = choose|k: int| 0 <= k < n.len() && n[k] == name;
                assert(m[k] == name);
            }
            if m.contains(name) && name != pieces[0] {
                let k = choose|k: int| 0 <= k < m.len() && m[k] == name;
                assert(n[k] == name);
            }
        } else if pieces.len() > 1 {
            if matched_by(p, name) {
                let k = choose|k: int| 0 <= k < p.len() && fits_pieces(#[trigger] p[k], name);
                assert(fits_pieces(q[k], name));
            }
            if fits_pieces(pieces, name) {
                assert(fits_pieces(q[p.len() as int], name));
            }
            if matched_by(q, name) {
                let k = choose|k: int| 0 <= k < q.len() && fits_pieces(#[trigger] q[k], name);
                if k < p.len() {
                    assert(fits_pieces(p[k], name));
                }
            }
        }
    }
    assert forall|k: int| 0 <= k < patterns_after.len() implies (
    #[trigger] patterns_after[k])@.len() > 1 by {
        if k < patterns.len() {
            assert(patterns_after[k] == patterns[k]) by {
                if pieces.len() > 1 {
                    assert(patterns_after.drop_last()[k] == patterns_after[k]);
                }
            }
        } else {
            assert(texts_in(patterns_after.last()@).len() == pieces.len());
        }
    }
    assert forall|k: int| 0 <= k < q.len() implies b.contains(#[trigger] q[k]) by {
        if k < p.len() {
            assert(q[k] == p[k]);
            let x = choose|x: int| 0 <= x < a.len() && a[x] == p[k];
            assert(b[x] == p[k]);
        } else {
            assert(b[i] == q[k]);
        }
    }
    if exists|k: int| 0 <= k < i && (#[trigger] a[k]).len() > 1 {
        let k = choose|k: int| 0 <= k < i && (#[trigger] a[k]).len() > 1;
        assert(b[k].len() > 1);
    }
    if exists|k: int| 0 <= k < i + 1 && (#[trigger] b[k]).len() > 1 {
        let k = choose|k: int| 0 <= k < i + 1 && (#[trigger] b[k]).len() > 1;
        if k < i {
            assert(a[k].len() > 1);
        }
    }
    if pieces.len() > 1 {
        assert(b[i].len() > 1);
    }
    assert(b =~= a.push(pieces));
    assert forall|name: Text| #[trigger]
        texts_in(names_after).contains(name) == b.contains(seq![name]) by {
        assert(b.contains(seq![name]) == (a.contains(seq![name]) || pieces == seq![name])) by {
            if a.contains(seq![name]) {
                assert(b[a.index_of(seq![name])] == seq![name]);
            }
            assert(b[a.len() as int] == pieces);
        }
        assert(texts_in(names).contains(name) == a.contains(seq![name]));
        if pieces.len() == 1 {
            let (had, now) = (texts_in(names), texts_in(names_after));
            assert(now =~= had.push(pieces[0]));
            assert((pieces == seq![name]) == (pieces[0] == name)) by {
                if pieces[0] == name {
                    assert(pieces =~= seq![name]);
                }
            }
            if had.contains(name) {
                assert(now[had.index_of(name)] == name);
            }
            assert(now[had.len() as int] == pieces[0]);
        } else {
            assert(pieces != seq![name]) by {
                assert(seq![name].len() == 1);
            }
        }
    }
}

} // verus!

/// Whether a module can write each of these patterns: [`sayable`].
#[verus_spec(r =>
    requires
        forall|i: int| 0 <= i < patterns@.len() ==> (#[trigger] patterns@[i])@.len() > 1,
    ensures
        r == forall|i: int| 0 <= i < patterns@.len() ==> sayable(#[trigger] texts_of(patterns@)[i]),
)]
fn is_sayable(patterns: &[Vec<String>]) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= patterns@.len(),
            forall|k: int| 0 <= k < patterns@.len() ==> (#[trigger] patterns@[k])@.len() > 1,
            forall|k: int| 0 <= k < i ==> sayable(#[trigger] texts_of(patterns@)[k]),
        decreases patterns@.len() - i,
    ))]
    while i < patterns.len() {
        let pattern = &patterns[i];
        proof_decl! { let ghost pieces = texts_of(patterns@)[i as int]; }
        proof! { assert(pieces == texts_in(pattern@)); }
        let mut n = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i < patterns@.len(),
                n <= pattern@.len(),
                pieces == texts_in(pattern@),
                pieces == texts_of(patterns@)[i as int],
                forall|k: int| 0 <= k < n ==> !(#[trigger] pieces[k]).contains('*'),
                forall|k: int| 0 < k < n ==> !((#[trigger] pieces[k]).len() > 0 && pieces[k][0] == '$'),
            decreases pattern@.len() - n,
        ))]
        while n < pattern.len() {
            let piece = chars_of(&pattern[n]);
            proof! { assert(pieces[n as int] == piece@); }
            if n > 0 && !piece.is_empty() && piece[0] == '$' {
                return false;
            }
            let mut c = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    c <= piece@.len(),
                    i < patterns@.len(),
                    n < pattern@.len(),
                    pieces == texts_of(patterns@)[i as int],
                    pieces.len() == pattern@.len(),
                    pieces[n as int] == piece@,
                    forall|k: int| 0 <= k < c ==> #[trigger] piece@[k] != '*',
                decreases piece@.len() - c,
            ))]
            while c < piece.len() {
                if piece[c] == '*' {
                    proof! { assert(pieces[n as int][c as int] == '*'); }
                    return false;
                }
                c += 1;
            }
            n += 1;
        }
        i += 1;
    }
    true
}

/// The patterns of names as a module writes them, each once.
#[verus_spec(r =>
    ensures
        texts_in(r@).to_set() == Seq::new(
            patterns@.len(),
            |i: int| doubled(starred(texts_of(patterns@)[i])),
        ).to_set(),
)]
pub(super) fn like(patterns: &[Vec<String>]) -> Vec<String> {
    let mut like: Vec<String> = Vec::with_capacity(patterns.len());
    let mut i = 0;
    proof_decl! {
        let ghost said = Seq::new(patterns@.len(), |i: int| doubled(starred(texts_of(patterns@)[i])));
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= patterns@.len(),
            said == Seq::new(patterns@.len(), |i: int| doubled(starred(texts_of(patterns@)[i]))),
            forall|k: int| 0 <= k < i ==> texts_in(like@).contains(#[trigger] said[k]),
            forall|k: int| 0 <= k < like@.len() ==> said.contains((#[trigger] like@[k])@),
        decreases patterns@.len() - i,
    ))]
    while i < patterns.len() {
        let one = stored(&joined(&patterns[i]));
        proof_decl! { let ghost had = like@; }
        proof! {
            assert(texts_of(patterns@)[i as int] == texts_in(patterns@[i as int]@));
            assert(said[i as int] == one@);
        }
        if !has_name(&like, &one) {
            like.push(one);
            proof! {
                assert(texts_in(like@) =~= texts_in(had).push(one@));
                assert(texts_in(like@)[had.len() as int] == one@);
                assert forall|s: Text| #[trigger] texts_in(had).contains(s) implies texts_in(like@).contains(s) by {
                    let k = choose|k: int| 0 <= k < had.len() && texts_in(had)[k] == s;
                    assert(texts_in(like@)[k] == s);
                }
            }
        }
        i += 1;
    }
    proof! {
        assert forall|s: Text| texts_in(like@).contains(s) == #[trigger] said.contains(s) by {
            if texts_in(like@).contains(s) {
                let k = choose|k: int| 0 <= k < like@.len() && texts_in(like@)[k] == s;
                assert(like@[k]@ == s);
            }
            if said.contains(s) {
                let k = choose|k: int| 0 <= k < said.len() && said[k] == s;
                assert(texts_in(like@).contains(said[k]));
            }
        }
        assert(texts_in(like@).to_set() =~= said.to_set());
    }
    in_order(like)
}

/// Texts with a star between each two.
#[verus_spec(r =>
    ensures
        r@ == starred(texts_in(pieces@)),
)]
fn joined(pieces: &[String]) -> String {
    let mut out = String::new();
    let mut i = 0;
    proof_decl! { let ghost all = texts_in(pieces@); }
    proof! { assert(all.skip(0) =~= all); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= pieces@.len(),
            all == texts_in(pieces@),
            starred(all) == out@ + if i == 0 { starred(all) } else if i < all.len() { seq!['*'] + starred(all.skip(i as int)) } else { Seq::empty() },
        decreases pieces@.len() - i,
    ))]
    while i < pieces.len() {
        proof! {
            let rest = all.skip(i as int);
            assert(rest[0] == pieces@[i as int]@);
            assert(rest.skip(1) =~= all.skip(i + 1));
            assert(i == 0 ==> out@ =~= Seq::empty());
        }
        proof_decl! { let ghost before = out@; }
        if i > 0 {
            out.push('*');
        }
        out.push_str(&pieces[i]);
        i += 1;
        proof! {
            let more: Text = if i < all.len() { seq!['*'] + starred(all.skip(i as int)) } else { Seq::empty() };
            assert(starred(all) =~= out@ + more);
        }
    }
    proof! { assert(starred(all) =~= out@); }
    out
}

/// Names as a list of texts.
#[verus_spec(r =>
    ensures
        r.formal() == each(of@),
)]
pub(super) fn names_of(of: &[String]) -> crate::form::Json {
    let mut all = Vec::with_capacity(of.len());
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            all@.len() == i,
            forall|k: int| 0 <= k < i ==> crate::form::Value::formal(#[trigger] all@[k]) == of@[k].formal(),
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        all.push(crate::form::text(&of[i]));
        i += 1;
    }
    let r = crate::form::list(all);
    proof! { assert(r.formal()->List_0 =~= each(of@)->List_0); }
    r
}

verus! {

/// A name of a list is one of its set, and the other way round.
proof fn lemma_in_set(a: Seq<Text>, b: Seq<Text>, s: Text)
    requires
        a.to_set() == b.to_set(),
    ensures
        a.contains(s) == b.contains(s),
{
    assert(a.to_set().contains(s) == a.contains(s));
    assert(b.to_set().contains(s) == b.contains(s));
}

/// A command whose patterns a module can say has patterns that it can.
proof fn lemma_said(of: Seq<Pattern>, names: Seq<String>, patterns: Seq<Vec<String>>)
    requires
        lists(of, names, patterns),
        says_all(of),
    ensures
        forall|i: int| 0 <= i < patterns.len() ==> sayable(#[trigger] texts_of(patterns)[i]),
{
    assert forall|i: int| 0 <= i < patterns.len() implies sayable(
        #[trigger] texts_of(patterns)[i],
    ) by {
        let k = choose|k: int|
            0 <= k < piece_texts(of).len() && piece_texts(of)[k] == texts_of(patterns)[i];
        assert(patterns[i]@.len() > 1);
        assert(piece_texts(of)[k].len() > 1);
    }
}

/// The patterns that a module writes for a command take what the patterns take.
proof fn lemma_likes(patterns: Seq<Vec<String>>, likes: Seq<String>, name: Text)
    requires
        forall|i: int| 0 <= i < patterns.len() ==> (#[trigger] patterns[i])@.len() > 1,
        forall|i: int| 0 <= i < patterns.len() ==> sayable(#[trigger] texts_of(patterns)[i]),
        texts_in(likes).to_set() == Seq::new(
            patterns.len(),
            |i: int| doubled(starred(texts_of(patterns)[i])),
        ).to_set(),
    ensures
        (exists|i: int|
            0 <= i < texts_in(likes).len() && fits_name(
                #[trigger] texts_in(likes)[i],
                doubled(name),
            )) == matched_by(texts_of(patterns), name),
{
    let of = texts_of(patterns);
    let said = Seq::new(patterns.len(), |i: int| doubled(starred(texts_of(patterns)[i])));
    let all = texts_in(likes);
    if matched_by(of, name) {
        let i = choose|i: int| 0 <= i < of.len() && fits_pieces(#[trigger] of[i], name);
        assert(patterns[i]@.len() > 1);
        lemma_like_stored(of[i], name);
        assert(said[i] == doubled(starred(of[i])));
        assert(said.contains(said[i]));
        lemma_in_set(all, said, said[i]);
        let k = choose|k: int| 0 <= k < all.len() && all[k] == said[i];
        assert(fits_name(all[k], doubled(name)));
    }
    if exists|i: int| 0 <= i < all.len() && fits_name(#[trigger] all[i], doubled(name)) {
        let k = choose|k: int| 0 <= k < all.len() && fits_name(#[trigger] all[k], doubled(name));
        assert(all.contains(all[k]));
        lemma_in_set(all, said, all[k]);
        let i = choose|i: int| 0 <= i < said.len() && said[i] == all[k];
        assert(patterns[i]@.len() > 1);
        assert(sayable(of[i]));
        lemma_like_stored(of[i], name);
        assert(fits_pieces(of[i], name));
    }
}

/// What a `DROP` names is what goes.
proof fn lemma_drops(
    cols: meaning::Columns,
    of: Seq<Pattern>,
    names: Seq<String>,
    patterns: Seq<Vec<String>>,
    drop: Seq<String>,
    last: Seq<String>,
    likes: Seq<String>,
)
    requires
        lists(of, names, patterns),
        dropped(cols, piece_texts(of), cols.known, names, drop),
        texts_in(last).to_set() == texts_in(drop).to_set(),
        if cols.open && patterns.len() > 0 {
            &&& forall|i: int| 0 <= i < patterns.len() ==> sayable(#[trigger] texts_of(patterns)[i])
            &&& texts_in(likes).to_set() == Seq::new(
                patterns.len(),
                |i: int| doubled(starred(texts_of(patterns)[i])),
            ).to_set()
        } else {
            likes.len() == 0
        },
    ensures
        drops(
            cols,
            piece_texts(of),
            means::Naming { names: texts_in(last), like: texts_in(likes) },
        ),
{
    let pieces = piece_texts(of);
    let naming = means::Naming { names: texts_in(last), like: texts_in(likes) };
    reveal(told);
    assert forall|s: Text| naming.names.contains(s) implies exists|name: Text|
        matched_by(pieces, name) && s == #[trigger] doubled(name) by {
        lemma_in_set(texts_in(last), texts_in(drop), s);
        let k = choose|k: int| 0 <= k < drop.len() && texts_in(drop)[k] == s;
        assert(drop[k]@ == s);
    }
    assert forall|s: Text| #[trigger]
        opentide_semantics::value::own(s) implies !naming.names.contains(s) by {
        lemma_sort_own(s);
    }
    assert forall|name: Text| #[trigger]
        matched_by(pieces, name) && (cols.open || cols.known.contains_key(name) && meaning::stored(
            cols,
            name,
        ) == doubled(name)) implies opentide_semantics::nodes::names_it(naming, doubled(name)) by {
        lemma_sort_own(doubled(name));
        lemma_in_set(texts_in(last), texts_in(drop), doubled(name));
        assert(cols.known.contains_key(name) ==> meaning::stored(cols, name)
            == cols.known[name].stored);
        if texts_in(names).contains(name) {
            let k = choose|k: int| 0 <= k < names.len() && texts_in(names)[k] == name;
            assert(names[k]@ == name);
            assert(texts_in(drop).contains(doubled(names[k]@)));
            assert(naming.names.contains(doubled(name)));
        } else if cols.open {
            assert(matched_by(texts_of(patterns), name));
            assert(texts_of(patterns).len() > 0);
            assert(patterns.len() > 0);
            lemma_likes(patterns, likes, name);
            assert(!opentide_semantics::value::own(doubled(name)));
            assert(exists|i: int|
                0 <= i < naming.like.len() && fits_name(#[trigger] naming.like[i], doubled(name)));
        } else {
            assert(cols.known.contains_key(name));
            assert(texts_in(drop).contains(doubled(name)));
            assert(naming.names.contains(doubled(name)));
        }
    }
    assert forall|name: Text|
        opentide_semantics::nodes::names_it(naming, #[trigger] doubled(name)) implies matched_by(
        pieces,
        name,
    ) by {
        if naming.names.contains(doubled(name)) {
            let other = choose|other: Text|
                matched_by(pieces, other) && doubled(name) == #[trigger] doubled(other);
            lemma_doubled_one(name, other);
        } else {
            lemma_likes(patterns, likes, name);
        }
    }
}

/// The `map` that a `DROP` is gives what the command says.
proof fn lemma_drop_node(
    cols: meaning::Columns,
    input: formal::Json,
    base: formal::Json,
    node: formal::Json,
    of: Seq<Pattern>,
    drop: Seq<String>,
    likes: Seq<String>,
)
    requires
        is_node(
            base,
            "map"@,
            seq![("input"@, input), ("set"@, each_pair(Seq::empty())), ("drop"@, each(drop))],
        ),
        likes.len() == 0 && node == base || put_in(base, "drop_like"@, each(likes), node),
        drops(
            cols,
            piece_texts(of),
            means::Naming { names: texts_in(drop), like: texts_in(likes) },
        ),
    ensures
        forall|h: How, series: bool, by: Turns, may: spec_fn(Flow) -> bool|
            #![trigger gives(input, h, cols, series, turned(by, may))]
            gives(input, h, cols, series, turned(by, may)) && tidy(input, h, cols) && named_turns(
                by,
            ) ==> gives(
                node,
                h,
                projected_columns(cols, piece_texts(of), false),
                series,
                turned(by, then(may, standing(project_step(of, false)))),
            ) && tidy(node, h, projected_columns(cols, piece_texts(of), false)),
        forall|h: How, series: bool, may: spec_fn(Flow) -> bool|
            #![trigger gives(input, h, cols, series, may)]
            gives(input, h, cols, series, may) && tidy(input, h, cols) ==> gives(
                node,
                h,
                projected_columns(cols, piece_texts(of), false),
                series,
                then(may, dropped_step(of)),
            ),
{
    let naming = means::Naming { names: texts_in(drop), like: texts_in(likes) };
    let set: Moves = Seq::empty();
    let none: Seq<(String, Term)> = Seq::empty();
    let more = seq![("node"@, formal::Json::Str("map"@))] + seq![
        ("input"@, input),
        ("set"@, each_pair(none)),
        ("drop"@, each(drop)),
    ];
    lemma_drop_keys();
    assert(more =~= seq![
        ("node"@, formal::Json::Str("map"@)),
        ("input"@, input),
        ("set"@, each_pair(none)),
        ("drop"@, each(drop)),
    ]);
    reveal_with_fuel(member, 6);
    assert(get(base, "node"@) == member(more, "node"@));
    assert(get(base, "input"@) == member(more, "input"@));
    assert(get(base, "set"@) == member(more, "set"@));
    assert(get(base, "drop"@) == member(more, "drop"@));
    assert(get(base, "drop_like"@) == member(more, "drop_like"@));
    assert(get(base, "keep"@) == member(more, "keep"@));
    assert(get(base, "keep_like"@) == member(more, "keep_like"@));
    assert forall|p: means::Plan| #[trigger] says_plan(node, p) implies map_read(
        p,
        input,
        set,
        None,
        naming,
    ) by {
        lemma_map_read(node, input, none, set, None, (drop, likes), p);
    }
    assert forall|h: How, series: bool, by: Turns, may: spec_fn(Flow) -> bool|
        #![trigger gives(input, h, cols, series, turned(by, may))]
        gives(input, h, cols, series, turned(by, may)) && tidy(input, h, cols) && named_turns(
            by,
        ) implies gives(
        node,
        h,
        projected_columns(cols, piece_texts(of), false),
        series,
        turned(by, then(may, standing(project_step(of, false)))),
    ) && tidy(node, h, projected_columns(cols, piece_texts(of), false)) by {
        lemma_gives_drop(input, node, of, naming, h, cols, series, by, may);
    }
    assert forall|h: How, series: bool, may: spec_fn(Flow) -> bool|
        #![trigger gives(input, h, cols, series, may)]
        gives(input, h, cols, series, may) && tidy(input, h, cols) implies gives(
        node,
        h,
        projected_columns(cols, piece_texts(of), false),
        series,
        then(may, dropped_step(of)),
    ) by {
        lemma_gives_dropped(input, node, of, naming, h, cols, series, may);
    }
}

/// The names of the members of a `map` are apart.
proof fn lemma_drop_keys()
    ensures
        seq![
            "node"@,
            "input"@,
            "set"@,
            "drop"@,
            "drop_like"@,
            "keep"@,
            "keep_like"@,
        ].no_duplicates(),
{
    reveal_strlit("node");
    reveal_strlit("input");
    reveal_strlit("set");
    reveal_strlit("drop");
    reveal_strlit("drop_like");
    reveal_strlit("keep");
    reveal_strlit("keep_like");
    assert("node"@.len() == 4 && "input"@.len() == 5 && "set"@.len() == 3 && "drop"@.len() == 4
        && "drop_like"@.len() == 9 && "keep"@.len() == 4 && "keep_like"@.len() == 9);
    assert("node"@[0] == 'n' && "drop"@[0] == 'd' && "keep"@[0] == 'k' && "drop_like"@[0] == 'd'
        && "keep_like"@[0] == 'k');
    let all = seq!["node"@, "input"@, "set"@, "drop"@, "drop_like"@, "keep"@, "keep_like"@];
    assert forall|i: int, j: int| 0 <= i < all.len() && 0 <= j < all.len() && i != j implies all[i]
        != all[j] by {
        assert(all[i].len() != all[j].len() || all[i][0] != all[j][0]);
    }
}

// KEEP ------------------------------------------------------------------------------
/// Whether a name is one of those a `KEEP` leaves with a column that the query knows.
pub(super) open spec fn stays_named(
    cols: meaning::Columns,
    names: Seq<String>,
    patterns: Seq<Vec<String>>,
    name: Text,
) -> bool {
    texts_in(names).contains(name) || (cols.known.contains_key(name) || cols.clock && name
        == "@timestamp"@) && matched_by(texts_of(patterns), name)
}

/// The columns after a `KEEP`, all of them: [`kept_as`], and which names are known, what is
/// open and whether they are of ECS.
pub(super) open spec fn kept_pinned(
    cols: meaning::Columns,
    of: Seq<Seq<Text>>,
    after: meaning::Columns,
) -> bool {
    &&& kept_as(cols, of, after)
    &&& after.open == projected_columns(cols, of, true).open
    &&& after.ecs == (after.open && cols.ecs)
    &&& forall|name: Text| #[trigger]
        after.known.contains_key(name) == (of.contains(seq![name]) || (cols.known.contains_key(name)
            || cols.clock && name == "@timestamp"@) && matched_by(of, name))
}

/// The columns after a `RENAME`.
pub(super) open spec fn renamed_pinned(
    of: Seq<(Text, Text)>,
    before: meaning::Columns,
    after: meaning::Columns,
) -> bool {
    &&& after.open == before.open && after.ecs == before.ecs
    &&& after.clock == (before.clock && forall|i: int|
        0 <= i < of.len() ==> (#[trigger] of[i]).0 != "@timestamp"@)
    &&& forall|name: Text| #[trigger]
        after.known.contains_key(name) == (now_names(of).contains(name) || renamed_from(
            of,
            name,
        ) is Some && before.known.contains_key(name))
    &&& forall|name: Text| #[trigger]
        after.known.contains_key(name) ==> after.known[name] == if now_names(of).contains(name) {
            meaning::Column {
                stored: doubled(name),
                ..own_column(before, renamed_from(of, name)->0)
            }
        } else {
            before.known[name]
        }
}

/// Whether the names of the lowering's own that later stages read are those of a sort,
/// and have all that this one put its keys in.
pub(super) open spec fn carries(carried: Seq<Text>, by: Turns) -> bool {
    &&& named_turns(by)
    &&& forall|k: int| 0 <= k < by.len() ==> carried.contains((#[trigger] by[k]).0)
    &&& forall|s: Text| #[trigger] carried.contains(s) ==> sort_column(s)
}

/// One more name of a list.
proof fn lemma_name_more(names: Seq<String>, one: String)
    ensures
        forall|name: Text| #[trigger]
            texts_in(names.push(one)).contains(name) <==> texts_in(names).contains(name) || name
                == one@,
{
    let (a, b) = (texts_in(names), texts_in(names.push(one)));
    assert(b =~= a.push(one@));
    assert forall|name: Text| #[trigger] b.contains(name) <==> a.contains(name) || name == one@ by {
        if a.contains(name) {
            let k = a.index_of(name);
            assert(b[k] == name);
        }
        if name == one@ {
            assert(b[a.len() as int] == name);
        }
        if b.contains(name) && name != one@ {
            let k = b.index_of(name);
            assert(a[k] == name);
        }
    }
}

/// Whether each of these names has its column: set where it is stored elsewhere, kept
/// where it is stored as itself, and known under its own name.
pub(super) open spec fn keeps_named(
    cols: meaning::Columns,
    names: Seq<String>,
    set: Moves,
    keep: Seq<String>,
    known: Map<Text, meaning::Column>,
) -> bool {
    &&& forall|name: Text| #[trigger] known.contains_key(name) <==> texts_in(names).contains(name)
    &&& forall|name: Text| #[trigger]
        known.contains_key(name) ==> known[name] == own_column(cols, name)
    &&& forall|name: Text| #[trigger]
        texts_in(names).contains(name) ==> if meaning::stored(cols, name) == doubled(name) {
            texts_in(keep).contains(doubled(name))
        } else {
            set.contains((doubled(name), meaning::stored(cols, name)))
        }
    &&& forall|k: int| 0 <= k < set.len() ==> names_one(cols, names, #[trigger] set[k])
    &&& forall|s: Text| #[trigger] texts_in(keep).contains(s) ==> is_named(names, s)
}

/// Whether a name of the module is that of one of these.
pub(super) open spec fn is_named(names: Seq<String>, s: Text) -> bool {
    exists|name: Text| texts_in(names).contains(name) && s == #[trigger] doubled(name)
}

/// Whether a column is set to where one of these names is stored, under that name.
pub(super) open spec fn names_one(
    cols: meaning::Columns,
    names: Seq<String>,
    one: (Text, Text),
) -> bool {
    exists|name: Text|
        texts_in(names).contains(name) && meaning::stored(cols, name) != #[trigger] doubled(name)
            && one == (doubled(name), meaning::stored(cols, name))
}

/// One more name that is kept.
#[verifier::spinoff_prover]
proof fn lemma_keeps_one(
    cols: meaning::Columns,
    names: Seq<String>,
    one: String,
    set: Moves,
    keep: Seq<String>,
    known: Map<Text, meaning::Column>,
    set_after: Moves,
    keep_after: Seq<String>,
    known_after: Map<Text, meaning::Column>,
)
    requires
        keeps_named(cols, names, set, keep, known),
        known_after == known.insert(one@, own_column(cols, one@)),
        if meaning::stored(cols, one@) == doubled(one@) {
            &&& set_after == set
            &&& keep_after.len() == keep.len() + 1
            &&& keep_after =~= keep.push(keep_after.last())
            &&& keep_after.last()@ == doubled(one@)
        } else {
            &&& keep_after == keep
            &&& set_after == set.push((doubled(one@), meaning::stored(cols, one@)))
        },
    ensures
        keeps_named(cols, names.push(one), set_after, keep_after, known_after),
{
    let more = names.push(one);
    lemma_name_more(names, one);
    assert(texts_in(more).contains(one@));
    let s = doubled(one@);
    if meaning::stored(cols, one@) == s {
        lemma_name_more(keep, keep_after.last());
    }
    assert forall|x: (Text, Text)| set.contains(x) implies set_after.contains(x) by {
        let k = set.index_of(x);
        assert(set_after[k] == x);
    }
    assert(meaning::stored(cols, one@) != s ==> set_after.last() == (
        s,
        meaning::stored(cols, one@),
    ));
    assert forall|k: int| 0 <= k < set_after.len() implies names_one(
        cols,
        more,
        #[trigger] set_after[k],
    ) by {
        if k < set.len() {
            assert(set_after[k] == set[k]);
            let name = choose|name: Text|
                texts_in(names).contains(name) && meaning::stored(cols, name) != #[trigger] doubled(
                    name,
                ) && set[k] == (doubled(name), meaning::stored(cols, name));
            assert(texts_in(more).contains(name));
        }
    }
    assert forall|x: Text| #[trigger] texts_in(keep_after).contains(x) implies is_named(
        more,
        x,
    ) by {
        if texts_in(keep).contains(x) {
            assert(is_named(names, x));
            let name = choose|name: Text|
                texts_in(names).contains(name) && x == #[trigger] doubled(name);
            assert(texts_in(more).contains(name));
        } else {
            assert(x == s);
        }
    }
}

/// The columns of the names that are kept are those after a `KEEP`.
proof fn lemma_named_kept(
    cols: meaning::Columns,
    of: Seq<Pattern>,
    names: Seq<String>,
    patterns: Seq<Vec<String>>,
    all: Seq<String>,
    set: Moves,
    keep: Seq<String>,
    after: meaning::Columns,
)
    requires
        lists(of, names, patterns),
        forall|name: Text| #[trigger]
            texts_in(all).contains(name) <==> stays_named(cols, names, patterns, name),
        keeps_named(cols, all, set, keep, after.known),
        !after.clock,
        after.open == (cols.open && patterns.len() > 0),
        after.ecs == (after.open && cols.ecs),
    ensures
        kept_pinned(cols, piece_texts(of), after),
{
    let pieces = piece_texts(of);
    assert forall|name: Text| #[trigger]
        after.known.contains_key(name) == (pieces.contains(seq![name]) || (cols.known.contains_key(
            name,
        ) || cols.clock && name == "@timestamp"@) && matched_by(pieces, name)) by {
        assert(matched_by(pieces, name) == (texts_in(names).contains(name) || matched_by(
            texts_of(patterns),
            name,
        )));
        assert(texts_in(all).contains(name) <==> stays_named(cols, names, patterns, name));
        assert(after.known.contains_key(name) <==> texts_in(all).contains(name));
        assert(texts_in(names).contains(name) == pieces.contains(seq![name]));
    }
    assert forall|name: Text| #[trigger]
        matched_by(pieces, name) && known_to(cols, name) implies known_to(after, name) && (
    cols.known.contains_key(name) || cols.clock && name == "@timestamp"@
        ==> after.known.contains_key(name)) by {
        assert(matched_by(pieces, name) == (texts_in(names).contains(name) || matched_by(
            texts_of(patterns),
            name,
        )));
        assert(texts_in(all).contains(name) <==> stays_named(cols, names, patterns, name));
        assert(after.known.contains_key(name) <==> texts_in(all).contains(name));
    }
    assert forall|name: Text| #[trigger] after.known.contains_key(name) implies matched_by(
        pieces,
        name,
    ) by {
        assert(texts_in(all).contains(name));
    }
}

/// What the `map` of a `KEEP` has to say, of what the lowering made.
#[verifier::spinoff_prover]
proof fn lemma_named_say(
    cols: meaning::Columns,
    of: Seq<Pattern>,
    names: Seq<String>,
    patterns: Seq<Vec<String>>,
    all: Seq<String>,
    set: Moves,
    keep: Seq<String>,
    known: Map<Text, meaning::Column>,
    likes: Seq<String>,
    carried: Seq<Text>,
    by: Turns,
)
    requires
        lists(of, names, patterns),
        forall|name: Text| #[trigger]
            texts_in(all).contains(name) <==> stays_named(cols, names, patterns, name),
        keeps_named(cols, all, set, keep, known),
        carries(carried, by),
        if cols.open && patterns.len() > 0 {
            &&& forall|i: int| 0 <= i < patterns.len() ==> sayable(#[trigger] texts_of(patterns)[i])
            &&& texts_in(likes).to_set() == Seq::new(
                patterns.len(),
                |i: int| doubled(starred(texts_of(patterns)[i])),
            ).to_set()
        } else {
            likes.len() == 0
        },
    ensures
        keeps_say(
            cols,
            piece_texts(of),
            by,
            set,
            Some(means::Naming { names: texts_in(keep) + carried, like: texts_in(likes) }),
        ),
{
    let pieces = piece_texts(of);
    let stay = means::Naming { names: texts_in(keep) + carried, like: texts_in(likes) };
    assert forall|s: Text| #[trigger]
        stay.names.contains(s) <==> texts_in(keep).contains(s) || carried.contains(s) by {
        if texts_in(keep).contains(s) {
            assert(stay.names[texts_in(keep).index_of(s)] == s);
        }
        if carried.contains(s) {
            assert(stay.names[keep.len() + carried.index_of(s)] == s);
        }
        if stay.names.contains(s) {
            let k = stay.names.index_of(s);
            assert(k < keep.len() ==> texts_in(keep)[k] == s);
            assert(k >= keep.len() ==> carried[k - keep.len()] == s);
        }
    }
    assert forall|name: Text| #[trigger] matched_by(pieces, name) implies texts_in(all).contains(
        name,
    ) || !(cols.known.contains_key(name) || cols.clock && name == "@timestamp"@) && matched_by(
        texts_of(patterns),
        name,
    ) by {
        assert(texts_in(all).contains(name) <==> stays_named(cols, names, patterns, name));
    }
    assert forall|name: Text| #[trigger]
        matched_by(pieces, name) && meaning::stored(cols, name) != doubled(
            name,
        ) implies set.contains((doubled(name), meaning::stored(cols, name))) by {
        assert(texts_in(all).contains(name));
    }
    assert forall|k: int| 0 <= k < set.len() implies is_moved(cols, pieces, #[trigger] set[k]) by {
        assert(names_one(cols, all, set[k]));
        let name = choose|name: Text|
            texts_in(all).contains(name) && meaning::stored(cols, name) != #[trigger] doubled(name)
                && set[k] == (doubled(name), meaning::stored(cols, name));
        assert(stays_named(cols, names, patterns, name));
        assert(matched_by(pieces, name));
    }
    assert forall|name: Text| #[trigger]
        matched_by(pieces, name) && known_to(cols, name) && meaning::stored(cols, name) == doubled(
            name,
        ) implies opentide_semantics::nodes::names_it(stay, doubled(name)) by {
        lemma_sort_own(doubled(name));
        if texts_in(all).contains(name) {
            assert(texts_in(keep).contains(doubled(name)));
            assert(stay.names.contains(doubled(name)));
        } else {
            assert(cols.open);
            assert(matched_by(texts_of(patterns), name));
            assert(texts_of(patterns).len() > 0);
            assert(patterns.len() > 0);
            lemma_likes(patterns, likes, name);
            assert(!own(doubled(name)));
            let i = choose|i: int|
                0 <= i < texts_in(likes).len() && fits_name(
                    #[trigger] texts_in(likes)[i],
                    doubled(name),
                );
            assert(stay.like[i] == texts_in(likes)[i]);
        }
    }
    assert forall|name: Text|
        opentide_semantics::nodes::names_it(stay, #[trigger] doubled(name)) implies matched_by(
        pieces,
        name,
    ) by {
        lemma_sort_own(doubled(name));
        if stay.names.contains(doubled(name)) {
            assert(!carried.contains(doubled(name)));
            assert(is_named(all, doubled(name)));
            let other = choose|other: Text|
                texts_in(all).contains(other) && doubled(name) == #[trigger] doubled(other);
            lemma_doubled_one(name, other);
            assert(stays_named(cols, names, patterns, name));
        } else {
            lemma_likes(patterns, likes, name);
        }
    }
    assert forall|k: int| 0 <= k < by.len() implies opentide_semantics::nodes::names_it(
        stay,
        (#[trigger] by[k]).0,
    ) by {
        assert(carried.contains(by[k].0));
        assert(stay.names.contains(by[k].0));
    }
}

/// A plan whose rows have the columns of a `KEEP`, whatever sort its input is of, gives
/// what the command says.
proof fn lemma_keep_plain(
    cols: meaning::Columns,
    after: meaning::Columns,
    input: formal::Json,
    node: formal::Json,
    of: Seq<Pattern>,
    made: spec_fn(Record) -> Record,
    carried: Seq<Text>,
)
    requires
        kept_as(cols, piece_texts(of), after),
        forall|h: How| #[trigger] remakes(input, node, h, made),
        forall|by: Turns, row: Record|
            carries(carried, by) && apart(cols) && #[trigger] tidy_row(cols, row)
                ==> #[trigger] kept_row(cols, piece_texts(of), by, row, made(row)),
    ensures
        forall|h: How, series: bool, by: Turns, may: spec_fn(Flow) -> bool|
            #![trigger gives(input, h, cols, series, turned(by, may))]
            gives(input, h, cols, series, turned(by, may)) && tidy(input, h, cols) && carries(
                carried,
                by,
            ) ==> gives(
                node,
                h,
                after,
                series,
                turned(by, then(may, standing(project_step(of, true)))),
            ) && tidy(node, h, after),
{
    assert forall|h: How, series: bool, by: Turns, may: spec_fn(Flow) -> bool|
        #![trigger gives(input, h, cols, series, turned(by, may))]
        gives(input, h, cols, series, turned(by, may)) && tidy(input, h, cols) && carries(
            carried,
            by,
        ) implies gives(
        node,
        h,
        after,
        series,
        turned(by, then(may, standing(project_step(of, true)))),
    ) && tidy(node, h, after) by {
        assert(remakes(input, node, h, made));
        assert(apart(cols) ==> forall|row: Record| #[trigger]
            tidy_row(cols, row) ==> kept_row(cols, piece_texts(of), by, row, made(row)));
        lemma_gives_keep(input, node, of, made, h, cols, after, series, by, may);
    }
}

/// Whether every text between the stars of a pattern is empty.
pub(super) open spec fn all_empty(pieces: Seq<Text>) -> bool {
    forall|k: int| 0 <= k < pieces.len() ==> (#[trigger] pieces[k]).len() == 0
}

/// Whether `*` is one of the patterns.
pub(super) open spec fn is_every(patterns: Seq<Vec<String>>) -> bool {
    exists|i: int| 0 <= i < patterns.len() && all_empty(#[trigger] texts_of(patterns)[i])
}

/// `*` takes every name.
proof fn lemma_every_name(of: Seq<Pattern>, names: Seq<String>, patterns: Seq<Vec<String>>)
    requires
        lists(of, names, patterns),
        is_every(patterns),
    ensures
        forall|name: Text| #[trigger] matched_by(piece_texts(of), name),
{
    let i = choose|i: int| 0 <= i < patterns.len() && all_empty(#[trigger] texts_of(patterns)[i]);
    assert(patterns[i]@.len() > 1);
    assert forall|name: Text| #[trigger] matched_by(piece_texts(of), name) by {
        super::columns_proof::lemma_every(texts_of(patterns)[i], name);
        assert(matched_by(texts_of(patterns), name));
    }
}

/// The rows of a plan are those of `KEEP *` where no column is stored elsewhere.
proof fn lemma_kept_same(
    cols: meaning::Columns,
    of: Seq<Pattern>,
    names: Seq<String>,
    patterns: Seq<Vec<String>>,
    all: Seq<String>,
    set: Moves,
    keep: Seq<String>,
    known: Map<Text, meaning::Column>,
    carried: Seq<Text>,
)
    requires
        lists(of, names, patterns),
        is_every(patterns),
        forall|name: Text| #[trigger]
            texts_in(all).contains(name) <==> stays_named(cols, names, patterns, name),
        keeps_named(cols, all, set, keep, known),
        set.len() == 0,
    ensures
        forall|by: Turns, row: Record|
            carries(carried, by) && apart(cols) && #[trigger] tidy_row(cols, row)
                ==> #[trigger] kept_row(cols, piece_texts(of), by, row, row),
{
    let pieces = piece_texts(of);
    lemma_every_name(of, names, patterns);
    assert forall|by: Turns, row: Record|
        carries(carried, by) && apart(cols) && #[trigger] tidy_row(
            cols,
            row,
        ) implies #[trigger] kept_row(cols, pieces, by, row, row) by {
        assert forall|name: Text|
            one(value_at(row, #[trigger] doubled(name))) == one(
                value_at(row, meaning::stored(cols, name)),
            ) && (value_at(row, doubled(name)) is Missing || known_to(cols, name)) by {
            assert(matched_by(pieces, name));
            if meaning::stored(cols, name) != doubled(name) {
                assert(matched_by(texts_of(patterns), name) || texts_in(names).contains(name));
                assert(stays_named(cols, names, patterns, name));
                assert(texts_in(all).contains(name));
                assert(set.contains((doubled(name), meaning::stored(cols, name))));
            }
        }
    }
}

/// The names of the members of a `map` that a `KEEP` makes, read of it.
proof fn lemma_keep_members(
    base: formal::Json,
    input: formal::Json,
    set: Seq<(String, Term)>,
    keep: Option<Seq<String>>,
)
    requires
        is_node(
            base,
            "map"@,
            match keep {
                Some(keep) => seq![
                    ("input"@, input),
                    ("set"@, each_pair(set)),
                    ("keep"@, each(keep)),
                ],
                None => seq![("input"@, input), ("set"@, each_pair(set))],
            },
        ),
    ensures
        base is Object,
        get(base, "node"@) == Some(formal::Json::Str("map"@)),
        get(base, "input"@) == Some(input),
        get(base, "set"@) == Some(each_pair(set)),
        get(base, "keep"@) == match keep {
            Some(keep) => Some(each(keep)),
            None => None,
        },
        get(base, "keep_like"@) is None,
        get(base, "drop"@) is None,
        get(base, "drop_like"@) is None,
{
    lemma_drop_keys();
    let head = seq![("node"@, formal::Json::Str("map"@))];
    let more = match keep {
        Some(keep) => {
            let more = head + seq![
                ("input"@, input),
                ("set"@, each_pair(set)),
                ("keep"@, each(keep)),
            ];
            assert(more =~= seq![
                ("node"@, formal::Json::Str("map"@)),
                ("input"@, input),
                ("set"@, each_pair(set)),
                ("keep"@, each(keep)),
            ]);
            more
        },
        None => {
            let more = head + seq![("input"@, input), ("set"@, each_pair(set))];
            assert(more =~= seq![
                ("node"@, formal::Json::Str("map"@)),
                ("input"@, input),
                ("set"@, each_pair(set)),
            ]);
            more
        },
    };
    let all = seq!["node"@, "input"@, "set"@, "drop"@, "drop_like"@, "keep"@, "keep_like"@];
    assert(all[0] != all[1] && all[0] != all[2] && all[0] != all[3] && all[0] != all[4] && all[0]
        != all[5] && all[0] != all[6] && all[1] != all[2] && all[1] != all[3] && all[1] != all[4]
        && all[1] != all[5] && all[1] != all[6] && all[2] != all[3] && all[2] != all[4] && all[2]
        != all[5] && all[2] != all[6] && all[3] != all[5] && all[4] != all[5] && all[5] != all[6]);
    reveal_with_fuel(member, 6);
    assert(get(base, "node"@) == member(more, "node"@));
    assert(get(base, "input"@) == member(more, "input"@));
    assert(get(base, "set"@) == member(more, "set"@));
    assert(get(base, "drop"@) == member(more, "drop"@));
    assert(get(base, "drop_like"@) == member(more, "drop_like"@));
    assert(get(base, "keep"@) == member(more, "keep"@));
    assert(get(base, "keep_like"@) == member(more, "keep_like"@));
}

/// The `map` that a `KEEP` is gives what the command says.
#[verifier::spinoff_prover]
proof fn lemma_keep_node(
    cols: meaning::Columns,
    after: meaning::Columns,
    input: formal::Json,
    base: formal::Json,
    node: formal::Json,
    of: Seq<Pattern>,
    names: Seq<String>,
    patterns: Seq<Vec<String>>,
    all: Seq<String>,
    set: Seq<(String, Term)>,
    moves: Moves,
    keep: Seq<String>,
    last: Seq<String>,
    likes: Seq<String>,
    carried: Seq<Text>,
)
    requires
        lists(of, names, patterns),
        forall|name: Text| #[trigger]
            texts_in(all).contains(name) <==> stays_named(cols, names, patterns, name),
        keeps_named(cols, all, moves, keep, after.known),
        sets_say(set, moves),
        kept_as(cols, piece_texts(of), after),
        texts_in(last) == texts_in(keep) + carried,
        is_node(
            base,
            "map"@,
            seq![("input"@, input), ("set"@, each_pair(set)), ("keep"@, each(last))],
        ),
        likes.len() == 0 && node == base || put_in(base, "keep_like"@, each(likes), node),
        if cols.open && patterns.len() > 0 {
            &&& forall|i: int| 0 <= i < patterns.len() ==> sayable(#[trigger] texts_of(patterns)[i])
            &&& texts_in(likes).to_set() == Seq::new(
                patterns.len(),
                |i: int| doubled(starred(texts_of(patterns)[i])),
            ).to_set()
        } else {
            likes.len() == 0
        },
    ensures
        forall|h: How, series: bool, by: Turns, may: spec_fn(Flow) -> bool|
            #![trigger gives(input, h, cols, series, turned(by, may))]
            gives(input, h, cols, series, turned(by, may)) && tidy(input, h, cols) && carries(
                carried,
                by,
            ) ==> gives(
                node,
                h,
                after,
                series,
                turned(by, then(may, standing(project_step(of, true)))),
            ) && tidy(node, h, after),
{
    let stay = means::Naming { names: texts_in(last), like: texts_in(likes) };
    let made = row_maker(moves, Some(stay), no_names());
    lemma_keep_members(base, input, set, Some(last));
    lemma_drop_keys();
    let keys = seq!["node"@, "input"@, "set"@, "drop"@, "drop_like"@, "keep"@, "keep_like"@];
    assert(keys[6] != keys[0] && keys[6] != keys[1] && keys[6] != keys[2] && keys[6] != keys[3]
        && keys[6] != keys[4] && keys[6] != keys[5]);
    let none: Seq<String> = Seq::empty();
    assert(texts_in(none) =~= Seq::empty());
    assert forall|p: means::Plan| #[trigger] says_plan(node, p) implies map_read(
        p,
        input,
        moves,
        Some(stay),
        no_names(),
    ) by {
        lemma_map_read(node, input, set, moves, Some((last, likes)), (none, none), p);
    }
    assert forall|h: How| #[trigger] remakes(input, node, h, made) by {
        lemma_map_remakes(input, node, h, moves, Some(stay), no_names());
    }
    assert forall|by: Turns, row: Record|
        carries(carried, by) && apart(cols) && #[trigger] tidy_row(
            cols,
            row,
        ) implies #[trigger] kept_row(cols, piece_texts(of), by, row, made(row)) by {
        lemma_named_say(
            cols,
            of,
            names,
            patterns,
            all,
            moves,
            keep,
            after.known,
            likes,
            carried,
            by,
        );
        lemma_keep_made(by, cols, piece_texts(of), moves, Some(stay), row);
    }
    lemma_keep_plain(cols, after, input, node, of, made, carried);
}

/// The same of `KEEP *`, which keeps every column.
#[verifier::spinoff_prover]
proof fn lemma_keep_every(
    cols: meaning::Columns,
    after: meaning::Columns,
    input: formal::Json,
    node: formal::Json,
    of: Seq<Pattern>,
    names: Seq<String>,
    patterns: Seq<Vec<String>>,
    all: Seq<String>,
    set: Seq<(String, Term)>,
    moves: Moves,
    keep: Seq<String>,
    carried: Seq<Text>,
)
    requires
        lists(of, names, patterns),
        is_every(patterns),
        forall|name: Text| #[trigger]
            texts_in(all).contains(name) <==> stays_named(cols, names, patterns, name),
        keeps_named(cols, all, moves, keep, after.known),
        sets_say(set, moves),
        kept_as(cols, piece_texts(of), after),
        is_node(node, "map"@, seq![("input"@, input), ("set"@, each_pair(set))]),
    ensures
        forall|h: How, series: bool, by: Turns, may: spec_fn(Flow) -> bool|
            #![trigger gives(input, h, cols, series, turned(by, may))]
            gives(input, h, cols, series, turned(by, may)) && tidy(input, h, cols) && carries(
                carried,
                by,
            ) ==> gives(
                node,
                h,
                after,
                series,
                turned(by, then(may, standing(project_step(of, true)))),
            ) && tidy(node, h, after),
{
    let pieces = piece_texts(of);
    let made = row_maker(moves, None, no_names());
    lemma_keep_members(node, input, set, None);
    lemma_every_name(of, names, patterns);
    let none: Seq<String> = Seq::empty();
    assert(texts_in(none) =~= Seq::empty());
    assert forall|p: means::Plan| #[trigger] says_plan(node, p) implies map_read(
        p,
        input,
        moves,
        None,
        no_names(),
    ) by {
        lemma_map_read(node, input, set, moves, None, (none, none), p);
    }
    assert forall|h: How| #[trigger] remakes(input, node, h, made) by {
        lemma_map_remakes(input, node, h, moves, None, no_names());
    }
    assert forall|by: Turns| carries(carried, by) implies #[trigger] keeps_say(
        cols,
        pieces,
        by,
        moves,
        None,
    ) by {
        assert forall|name: Text| #[trigger]
            matched_by(pieces, name) && meaning::stored(cols, name) != doubled(
                name,
            ) implies moves.contains((doubled(name), meaning::stored(cols, name))) by {
            assert(matched_by(texts_of(patterns), name) || texts_in(names).contains(name));
            assert(stays_named(cols, names, patterns, name));
            assert(texts_in(all).contains(name));
        }
        assert forall|k: int| 0 <= k < moves.len() implies is_moved(
            cols,
            pieces,
            #[trigger] moves[k],
        ) by {
            assert(names_one(cols, all, moves[k]));
            let name = choose|name: Text|
                texts_in(all).contains(name) && meaning::stored(cols, name) != #[trigger] doubled(
                    name,
                ) && moves[k] == (doubled(name), meaning::stored(cols, name));
            assert(matched_by(pieces, name));
        }
    }
    assert forall|by: Turns, row: Record|
        carries(carried, by) && apart(cols) && #[trigger] tidy_row(
            cols,
            row,
        ) implies #[trigger] kept_row(cols, pieces, by, row, made(row)) by {
        assert(keeps_say(cols, pieces, by, moves, None));
        lemma_keep_made(by, cols, pieces, moves, None, row);
    }
    lemma_keep_plain(cols, after, input, node, of, made, carried);
}

// RENAME ----------------------------------------------------------------------------
/// The old and the new name of each clause.
pub(super) open spec fn stages_clauses(of: Seq<Rename>) -> Seq<(Text, Text)> {
    super::stages::clauses(of)
}

/// The names of a list of columns.
pub(super) open spec fn names_now(now: Seq<(String, Column)>) -> Seq<Text> {
    now.map_values(|one: (String, Column)| one.0@)
}

/// What the lowering has while it goes over the clauses: `now` has each name that a
/// clause gave with the column it comes from, `drop` has the old names, and every other
/// name is as it was before.
pub(super) open spec fn moving(
    of: Seq<(Text, Text)>,
    cols: meaning::Columns,
    now: Seq<(String, Column)>,
    drop: Seq<String>,
    held: meaning::Columns,
) -> bool {
    &&& names_now(now).no_duplicates()
    &&& forall|k: int| 0 <= k < now.len() ==> comes_from(of, cols, #[trigger] now[k])
    &&& forall|name: Text| #[trigger]
        names_now(now).contains(name) || as_before(of, cols, drop, held, name)
    &&& forall|s: Text| #[trigger] texts_in(drop).contains(s) ==> !own(s)
    &&& held.open == cols.open
    &&& held.ecs == cols.ecs
}

/// Whether a name has the column it comes from.
pub(super) open spec fn comes_from(
    of: Seq<(Text, Text)>,
    cols: meaning::Columns,
    one: (String, Column),
) -> bool {
    renamed_from(of, one.0@) is Some && column_of(one.1) == read_as(
        cols,
        renamed_from(of, one.0@)->0,
    )
}

/// The column of a name as the lowering reads it.
pub(super) open spec fn read_as(cols: meaning::Columns, name: Text) -> meaning::Column {
    meaning::Column { stored: meaning::stored(cols, name), ..own_column(cols, name) }
}

/// Whether a name that no clause gave is as it was, or was renamed away.
pub(super) open spec fn as_before(
    of: Seq<(Text, Text)>,
    cols: meaning::Columns,
    drop: Seq<String>,
    held: meaning::Columns,
    name: Text,
) -> bool {
    match renamed_from(of, name) {
        None => {
            &&& texts_in(drop).contains(doubled(name))
            &&& !held.known.contains_key(name)
            &&& !(held.clock && name == "@timestamp"@)
        },
        Some(from) => {
            &&& from == name
            &&& !texts_in(drop).contains(doubled(name))
            &&& held.known.contains_key(name) == cols.known.contains_key(name)
            &&& cols.known.contains_key(name) ==> held.known[name] == cols.known[name]
            &&& name == "@timestamp"@ ==> held.clock == cols.clock
        },
    }
}

proof fn lemma_moving_start(cols: meaning::Columns, now: Seq<(String, Column)>, drop: Seq<String>)
    requires
        now.len() == 0,
        drop.len() == 0,
    ensures
        moving(Seq::empty(), cols, now, drop, cols),
{
    assert forall|name: Text| #[trigger]
        names_now(now).contains(name) || as_before(Seq::empty(), cols, drop, cols, name) by {}
}

/// The clauses before one are there where those with it are.
proof fn lemma_there_before(of: Seq<(Text, Text)>, n: int)
    requires
        0 <= n < of.len(),
        all_there(of.take(n + 1)),
    ensures
        all_there(of.take(n)),
        renamed_from(of.take(n), of[n].0) is Some,
{
    let (a, b) = (of.take(n), of.take(n + 1));
    assert(b.take(n) =~= a);
    assert(b[n] == of[n]);
    assert forall|i: int| 0 <= i < a.len() implies renamed_from(
        #[trigger] a.take(i),
        a[i].0,
    ) is Some by {
        assert(a.take(i) =~= b.take(i));
        assert(a[i] == b[i]);
    }
}

/// One more clause.
#[verifier::spinoff_prover]
proof fn lemma_moving_one(
    of: Seq<(Text, Text)>,
    one: (Text, Text),
    cols: meaning::Columns,
    now: Seq<(String, Column)>,
    drop: Seq<String>,
    held: meaning::Columns,
    rest: Seq<(String, Column)>,
    from: meaning::Column,
    mid: Seq<(String, Column)>,
    after: Seq<(String, Column)>,
    gone: Seq<String>,
    left: meaning::Columns,
)
    requires
        moving(of, cols, now, drop, held),
        renamed_from(of, one.0) is Some,
        took_away(now, rest, one.0),
        if names_now(now).contains(one.0) {
            exists|k: int|
                0 <= k < now.len() && (#[trigger] now[k]).0@ == one.0 && from == column_of(now[k].1)
        } else {
            from == read_as(held, one.0)
        },
        took_away(rest, mid, one.1),
        after.len() == mid.len() + 1,
        after =~= mid.push(after.last()),
        after.last().0@ == one.1,
        column_of(after.last().1) == from,
        gone.len() == drop.len() + 1,
        gone =~= drop.push(gone.last()),
        gone.last()@ == doubled(one.0),
        left == (meaning::Columns {
            known: held.known.remove(one.0),
            clock: held.clock && one.0 != "@timestamp"@,
            ..held
        }),
    ensures
        moving(of.push(one), cols, after, gone, left),
{
    let (old, new) = one;
    let all = of.push(one);
    assert(all.drop_last() =~= of);
    lemma_name_more(drop, gone.last());
    lemma_sort_own(doubled(old));
    let (a, b) = (names_now(mid), names_now(after));
    assert(b =~= a.push(new));
    assert(!a.contains(new));
    assert(b.no_duplicates());
    assert(b[a.len() as int] == new);
    assert(names_now(now).contains(old) || as_before(of, cols, drop, held, old));
    assert(from == read_as(cols, renamed_from(of, old)->0));
    assert forall|k: int| 0 <= k < after.len() implies comes_from(
        all,
        cols,
        #[trigger] after[k],
    ) by {
        if k < mid.len() {
            assert(after[k] == mid[k]);
            assert(a[k] == mid[k].0@);
            assert(a.contains(mid[k].0@));
            let m = choose|m: int| 0 <= m < rest.len() && rest[m] == mid[k];
            assert(names_now(rest)[m] == mid[k].0@);
            assert(names_now(rest).contains(mid[k].0@));
            let q = choose|q: int| 0 <= q < now.len() && now[q] == rest[m];
            assert(comes_from(of, cols, now[q]));
        }
    }
    assert forall|name: Text| #[trigger]
        b.contains(name) || as_before(all, cols, gone, left, name) by {
        assert(names_now(now).contains(name) || as_before(of, cols, drop, held, name));
        lemma_doubled_one(name, old);
        if a.contains(name) {
            assert(b[a.index_of(name)] == name);
        }
        if name != old && name != new && names_now(now).contains(name) {
            assert(names_now(rest).contains(name));
            assert(a.contains(name));
        }
    }
}

/// Whether a list is another without the one of a name, if it has one.
pub(super) open spec fn took_away(
    before: Seq<(String, Column)>,
    after: Seq<(String, Column)>,
    name: Text,
) -> bool {
    names_now(before).no_duplicates() ==> {
        &&& names_now(after).no_duplicates()
        &&& forall|other: Text| #[trigger]
            names_now(after).contains(other) <==> names_now(before).contains(other) && other != name
        &&& forall|k: int| 0 <= k < after.len() ==> before.contains(#[trigger] after[k])
    }
}

/// A list without the one of a name.
proof fn lemma_took(before: Seq<(String, Column)>, at: int, name: Text)
    requires
        0 <= at < before.len(),
        before[at].0@ == name,
    ensures
        took_away(before, before.remove(at), name),
{
    let after = before.remove(at);
    let (a, b) = (names_now(before), names_now(after));
    assert(b =~= a.remove(at));
    if a.no_duplicates() {
        assert forall|k: int| 0 <= k < after.len() implies #[trigger] after[k] == before[if k < at {
            k
        } else {
            k + 1
        }] by {}
        assert forall|other: Text| #[trigger]
            b.contains(other) <==> a.contains(other) && other != name by {
            if b.contains(other) {
                let k = b.index_of(other);
                assert(a[if k < at {
                    k
                } else {
                    k + 1
                }] == other);
                assert(a[at] == name);
            }
            if a.contains(other) && other != name {
                let k = a.index_of(other);
                assert(k != at);
                assert(b[if k < at {
                    k
                } else {
                    k - 1
                }] == other);
            }
        }
    }
}

/// One clause more changes the names of `now` as [`now_names`] says.
proof fn lemma_now_names(
    had: Seq<(String, Column)>,
    rest: Seq<(String, Column)>,
    mid: Seq<(String, Column)>,
    now: Seq<(String, Column)>,
    old_name: Text,
    new_name: Text,
)
    requires
        names_now(had).no_duplicates(),
        took_away(had, rest, old_name),
        took_away(rest, mid, new_name),
        now.len() == mid.len() + 1,
        now.drop_last() =~= mid,
        now.last().0@ == new_name,
    ensures
        names_now(now).no_duplicates(),
        names_now(now).to_set() =~= names_now(had).to_set().remove(old_name).insert(new_name),
{
    let (a, b) = (names_now(mid), names_now(now));
    assert(now =~= mid.push(now.last()));
    assert(b =~= a.push(new_name));
    assert(!a.contains(new_name));
    assert forall|name: Text| #[trigger]
        b.contains(name) <==> a.contains(name) || name == new_name by {
        if a.contains(name) {
            assert(b[a.index_of(name)] == name);
        }
        assert(b[a.len() as int] == new_name);
        if b.contains(name) && name != new_name {
            assert(a[b.index_of(name)] == name);
        }
    }
    assert forall|i: int, j: int| 0 <= i < b.len() && 0 <= j < b.len() && i != j implies b[i]
        != b[j] by {
        if i < a.len() && j < a.len() {
        } else if i < a.len() {
            assert(a.contains(b[i]));
        } else {
            assert(a.contains(b[j]));
        }
    }
    assert forall|name: Text| #[trigger]
        names_now(now).to_set().contains(name) == names_now(had).to_set().remove(old_name).insert(
            new_name,
        ).contains(name) by {
        assert(b.to_set().contains(name) == b.contains(name));
        assert(names_now(had).to_set().contains(name) == names_now(had).contains(name));
    }
}

/// What [`moving`] and [`known_set`] say of the columns, as [`renamed_pinned`] has it.
proof fn lemma_renamed_pinned(
    of: Seq<(Text, Text)>,
    cols: meaning::Columns,
    now: Seq<(String, Column)>,
    drop: Seq<String>,
    held: meaning::Columns,
    after: meaning::Columns,
)
    requires
        all_there(of) ==> moving(of, cols, now, drop, held),
        all_there(of),
        known_set(now, held.known, after.known),
        after == (meaning::Columns { known: after.known, ..held }),
        names_now(now).to_set() =~= now_names(of),
        held.clock == (cols.clock && forall|k: int|
            0 <= k < of.len() ==> (#[trigger] of[k]).0 != "@timestamp"@),
    ensures
        renamed_pinned(of, cols, after),
{
    assert forall|name: Text| #[trigger]
        after.known.contains_key(name) == (now_names(of).contains(name) || renamed_from(
            of,
            name,
        ) is Some && cols.known.contains_key(name)) by {
        assert(names_now(now).to_set().contains(name) == names_now(now).contains(name));
        assert(names_now(now).contains(name) || as_before(of, cols, drop, held, name));
        if names_now(now).contains(name) {
            let k = names_now(now).index_of(name);
            assert(comes_from(of, cols, now[k]));
        }
    }
    assert forall|name: Text| #[trigger] after.known.contains_key(name) implies after.known[name]
        == if now_names(of).contains(name) {
        meaning::Column { stored: doubled(name), ..own_column(cols, renamed_from(of, name)->0) }
    } else {
        cols.known[name]
    } by {
        assert(names_now(now).to_set().contains(name) == names_now(now).contains(name));
        assert(names_now(now).contains(name) || as_before(of, cols, drop, held, name));
        if names_now(now).contains(name) {
            let k = names_now(now).index_of(name);
            assert(comes_from(of, cols, now[k]));
        }
    }
}

/// The same, or a list that has none of the name.
proof fn lemma_taken_away(before: Seq<(String, Column)>, after: Seq<(String, Column)>, name: Text)
    requires
        after == before && !names_now(before).contains(name) || exists|at: int|
            0 <= at < before.len() && before[at].0@ == name && after == #[trigger] before.remove(
                at,
            ),
    ensures
        took_away(before, after, name),
{
    if names_now(before).contains(name) || after != before {
        let at = choose|at: int|
            0 <= at < before.len() && before[at].0@ == name && after == #[trigger] before.remove(
                at,
            );
        lemma_took(before, at, name);
    } else {
        assert forall|k: int| 0 <= k < after.len() implies before.contains(#[trigger] after[k]) by {
            assert(before[k] == after[k]);
        }
    }
}

/// The columns once each of these is set under its own name.
pub(super) open spec fn known_set(
    now: Seq<(String, Column)>,
    held: Map<Text, meaning::Column>,
    known: Map<Text, meaning::Column>,
) -> bool {
    &&& forall|name: Text| #[trigger]
        known.contains_key(name) <==> held.contains_key(name) || names_now(now).contains(name)
    &&& forall|name: Text| #[trigger]
        known.contains_key(name) && !names_now(now).contains(name) ==> known[name] == held[name]
    &&& names_now(now).no_duplicates() ==> forall|k: int|
        0 <= k < now.len() ==> known[(#[trigger] now[k]).0@] == (meaning::Column {
            stored: doubled(now[k].0@),
            ..column_of(now[k].1)
        })
}

proof fn lemma_known_set(
    now: Seq<(String, Column)>,
    one: (String, Column),
    held: Map<Text, meaning::Column>,
    known: Map<Text, meaning::Column>,
    after: Map<Text, meaning::Column>,
)
    requires
        known_set(now, held, known),
        after == known.insert(
            one.0@,
            meaning::Column { stored: doubled(one.0@), ..column_of(one.1) },
        ),
    ensures
        known_set(now.push(one), held, after),
{
    let more = now.push(one);
    let (a, b) = (names_now(now), names_now(more));
    assert(b =~= a.push(one.0@));
    assert forall|name: Text| #[trigger]
        b.contains(name) <==> a.contains(name) || name == one.0@ by {
        if a.contains(name) {
            assert(b[a.index_of(name)] == name);
        }
        assert(b[a.len() as int] == one.0@);
        if b.contains(name) && name != one.0@ {
            assert(a[b.index_of(name)] == name);
        }
    }
    assert forall|name: Text| #[trigger]
        after.contains_key(name) <==> held.contains_key(name) || b.contains(name) by {
        assert(known.contains_key(name) <==> held.contains_key(name) || a.contains(name));
    }
    assert forall|name: Text| #[trigger]
        after.contains_key(name) && !b.contains(name) implies after[name] == held[name] by {
        assert(known.contains_key(name));
    }
    if b.no_duplicates() {
        assert(a.no_duplicates()) by {
            assert forall|i: int, j: int| 0 <= i < j < a.len() implies a[i] != a[j] by {
                assert(b[i] == a[i] && b[j] == a[j]);
            }
        }
        assert forall|k: int| 0 <= k < more.len() implies after[(#[trigger] more[k]).0@] == (
        meaning::Column { stored: doubled(more[k].0@), ..column_of(more[k].1) }) by {
            if k < now.len() {
                assert(more[k] == now[k]);
                assert(b[k] == now[k].0@ && b[a.len() as int] == one.0@);
            }
        }
    }
}

/// Whether a list sets a column of a name.
pub(super) open spec fn sets_name(set: Seq<(String, Term)>, s: Text) -> bool {
    exists|k: int| 0 <= k < set.len() && (#[trigger] set[k]).0@ == s
}

/// What the `map` of a `RENAME` has to say, of what the lowering made.
#[verifier::spinoff_prover]
proof fn lemma_moved_say(
    of: Seq<(Text, Text)>,
    cols: meaning::Columns,
    now: Seq<(String, Column)>,
    drop: Seq<String>,
    held: meaning::Columns,
    set: Seq<(String, Term)>,
    moves: Moves,
    last: Seq<String>,
    after: meaning::Columns,
)
    requires
        moving(of, cols, now, drop, held),
        names_now(now).to_set() =~= now_names(of),
        sets_say(set, moves),
        moves == Seq::new(now.len(), |k: int| (doubled(now[k].0@), now[k].1.stored@)),
        known_set(now, held.known, after.known),
        after == (meaning::Columns { known: after.known, ..held }),
        forall|s: Text| #[trigger]
            texts_in(last).contains(s) <==> texts_in(drop).contains(s) && !sets_name(set, s),
    ensures
        renames_say(
            of,
            cols,
            moves,
            means::Naming { names: texts_in(last), like: Seq::empty() },
            after,
        ),
{
    let naming = means::Naming { names: texts_in(last), like: Seq::empty() };
    assert forall|k: int| 0 <= k < moves.len() implies is_renamed(
        of,
        cols,
        #[trigger] moves[k],
    ) by {
        assert(comes_from(of, cols, now[k]));
        assert(column_of(now[k].1).stored == now[k].1.stored@);
        assert(moves[k].0 == doubled(now[k].0@));
    }
    assert forall|name: Text| #[trigger] goes_or_stays(of, cols, moves, naming, after, name) by {
        let s = doubled(name);
        lemma_sort_own(s);
        assert(sets_name(set, s) == names_now(now).contains(name)) by {
            if sets_name(set, s) {
                let k = choose|k: int| 0 <= k < set.len() && (#[trigger] set[k]).0@ == s;
                assert(set[k].0@ == moves[k].0);
                lemma_doubled_one(name, now[k].0@);
                assert(names_now(now)[k] == name);
            }
            if names_now(now).contains(name) {
                let k = names_now(now).index_of(name);
                assert(moves[k].0 == s);
                assert(set[k].0@ == s);
            }
        }
        assert(texts_in(last).contains(s) <==> texts_in(drop).contains(s) && !sets_name(set, s));
        assert(names_now(now).to_set().contains(name) == names_now(now).contains(name));
        if names_now(now).contains(name) {
            let k = names_now(now).index_of(name);
            assert(comes_from(of, cols, now[k]));
            assert(now[k].0@ == name);
            assert(moves[k] == (s, now[k].1.stored@));
            assert(column_of(now[k].1).stored == now[k].1.stored@);
            assert(moves.contains((s, now[k].1.stored@)));
            assert(after.known.contains_key(name));
        } else {
            assert(as_before(of, cols, drop, held, name));
            assert(after.known.contains_key(name) == held.known.contains_key(name));
            assert forall|k: int| 0 <= k < moves.len() implies (#[trigger] moves[k]).0 != s by {
                assert(set[k].0@ == moves[k].0);
            }
        }
    }
}

/// The `map` that a `RENAME` is gives what the command says.
#[verifier::spinoff_prover]
proof fn lemma_rename_node(
    of: Seq<(Text, Text)>,
    cols: meaning::Columns,
    after: meaning::Columns,
    input: formal::Json,
    base: formal::Json,
    node: formal::Json,
    set: Seq<(String, Term)>,
    moves: Moves,
    drop: Seq<String>,
)
    requires
        all_there(of),
        sets_say(set, moves),
        renames_say(
            of,
            cols,
            moves,
            means::Naming { names: texts_in(drop), like: Seq::empty() },
            after,
        ),
        is_node(base, "map"@, seq![("input"@, input), ("set"@, each_pair(set))]),
        put_in(base, "drop"@, each(drop), node),
    ensures
        forall|h: How, series: bool, by: Turns, may: spec_fn(Flow) -> bool|
            #![trigger gives(input, h, cols, series, turned(by, may))]
            gives(input, h, cols, series, turned(by, may)) && tidy(input, h, cols) && named_turns(
                by,
            ) ==> gives(node, h, after, series, turned(by, then(may, standing(rename_step(of)))))
                && tidy(node, h, after),
{
    let naming = means::Naming { names: texts_in(drop), like: Seq::empty() };
    lemma_keep_members(base, input, set, None);
    lemma_drop_keys();
    let keys = seq!["node"@, "input"@, "set"@, "drop"@, "drop_like"@, "keep"@, "keep_like"@];
    assert(keys[3] != keys[0] && keys[3] != keys[1] && keys[3] != keys[2] && keys[3] != keys[4]
        && keys[3] != keys[5] && keys[3] != keys[6]);
    let none: Seq<String> = Seq::empty();
    assert(texts_in(none) =~= Seq::empty());
    assert forall|p: means::Plan| #[trigger] says_plan(node, p) implies map_read(
        p,
        input,
        moves,
        None,
        naming,
    ) by {
        lemma_map_read(node, input, set, moves, None, (drop, none), p);
    }
    assert forall|h: How, series: bool, by: Turns, may: spec_fn(Flow) -> bool|
        #![trigger gives(input, h, cols, series, turned(by, may))]
        gives(input, h, cols, series, turned(by, may)) && tidy(input, h, cols) && named_turns(
            by,
        ) implies gives(node, h, after, series, turned(by, then(may, standing(rename_step(of)))))
        && tidy(node, h, after) by {
        lemma_map_remakes(input, node, h, moves, None, naming);
        lemma_gives_rename(input, node, of, moves, naming, h, cols, after, series, by, may);
    }
}

} // verus!
/// Whether `*` is one of the patterns: all it has between its stars is empty.
#[verus_spec(r =>
    ensures
        r == is_every(patterns@),
)]
fn has_every(patterns: &[Vec<String>]) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= patterns@.len(),
            forall|m: int| 0 <= m < i ==> !all_empty(#[trigger] texts_of(patterns@)[m]),
        decreases patterns@.len() - i,
    ))]
    while i < patterns.len() {
        let pattern = &patterns[i];
        proof_decl! { let ghost pieces = texts_of(patterns@)[i as int]; }
        proof! { assert(pieces == texts_in(pattern@)); }
        let mut n = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                pieces == texts_in(pattern@),
            invariant_except_break
                n <= pattern@.len(),
                forall|k: int| 0 <= k < n ==> (#[trigger] pieces[k]).len() == 0,
            ensures
                n <= pattern@.len(),
                n < pattern@.len() ==> pieces[n as int].len() != 0,
                forall|k: int| 0 <= k < n ==> (#[trigger] pieces[k]).len() == 0,
            decreases pattern@.len() - n,
        ))]
        while n < pattern.len() {
            let piece = chars_of(&pattern[n]);
            proof! { assert(pieces[n as int] == piece@); }
            if !piece.is_empty() {
                break;
            }
            n += 1;
        }
        if n == pattern.len() {
            return true;
        }
        proof! { assert(pieces[n as int].len() != 0); }
        i += 1;
    }
    false
}

/// Where a name is among some columns.
#[verus_spec(r =>
    ensures
        match r {
            Some(at) => at < now@.len() && now@[at as int].0@ == name@,
            None => !names_now(now@).contains(name@),
        },
)]
fn place_of(now: &[(String, Column)], name: &str) -> Option<usize> {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= now@.len(),
            forall|k: int| 0 <= k < i ==> (#[trigger] now@[k]).0@ != name@,
        decreases now@.len() - i,
    ))]
    while i < now.len() {
        if now[i].0.as_str() == name {
            return Some(i);
        }
        i += 1;
    }
    proof! {
        if names_now(now@).contains(name@) {
            let k = names_now(now@).index_of(name@);
            assert(now@[k].0@ == name@);
        }
    }
    None
}

/// Whether one of some columns that are set has this name.
#[verus_spec(r =>
    ensures
        r == sets_name(set@, name@),
)]
fn is_set(set: &[(String, Term)], name: &str) -> bool {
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
