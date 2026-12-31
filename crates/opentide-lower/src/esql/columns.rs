//! `KEEP`, `DROP` and `RENAME`.
//!
//! Verus: pending #5242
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
use opentide_semantics::value::Text;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::columns_proof::{
    Moves, drops, lemma_doubled_one, lemma_gives_drop, lemma_like_stored, lemma_map_read,
    lemma_sort_own, map_read, named_turns, project_step, sayable, standing, starred, texts_in,
    tidy,
};
use super::expr::{Column, Columns, Lower};
#[cfg(verus_keep_ghost)]
use super::fits::{cols_of, column_of, keeps, known_of};
#[cfg(verus_keep_ghost)]
use super::meaning;
use super::plan_is_at;
#[cfg(verus_keep_ghost)]
use super::sorted_proof::{Turns, turned};
#[cfg(verus_keep_ghost)]
use super::staged::{How, gives, then};
#[cfg(verus_keep_ghost)]
use super::stages::{Flow, all_read, fits_pieces, matched_by, piece_texts, projected_columns};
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

broadcast use super::fits::lemma_extends_refl, super::fits::lemma_extends_trans;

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
fn chars_of(of: &str) -> Vec<char> {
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

/// Whether a name is one of these.
#[verus_spec(r =>
    ensures
        r == texts_in(names@).contains(name@),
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
fn in_order(mut names: Vec<String>) -> Vec<String> {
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
    // unproved(pending #5242)
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        ensures
            keeps(*old(self), *final(self)),
    )]
    fn columns_boxed(&mut self, plan: Plan, at: ByteSpan, called: &str, of: &[Pattern]) -> Plan {
        let args = self.texts(of.iter().map(|one| one.at));
        self.boxed_stage(at, called, args, BoxRows::Each, vec![plan], None)
    }

    // unproved(pending #5242)
    #[verus_verify(external_body)]
    pub(super) fn keep_columns(&mut self, plan: Plan, at: ByteSpan, of: &[Pattern]) -> Plan {
        let Some((mut names, patterns)) = Self::patterns(of) else {
            return self.columns_boxed(plan, at, "keep", of);
        };
        let seen: Vec<String> = (self.env.columns.list().iter())
            .map(|(name, _)| name.clone())
            .collect();
        let clock = (self.env.clock && !self.env.columns.has("@timestamp"))
            .then(|| "@timestamp".to_owned());
        for name in seen.into_iter().chain(clock) {
            if patterns.iter().any(|p| Self::fits(&name, p)) {
                names.push(name);
            }
        }
        let every = patterns.iter().any(|p| p.iter().all(String::is_empty));
        if self.env.open && !every && !is_sayable(&patterns) {
            return self.columns_boxed(plan, at, "keep", of);
        }
        names.sort_unstable();
        names.dedup();
        let columns: Vec<(String, Column)> = names
            .into_iter()
            .map(|name| {
                let column = self.env.column(&name);
                (name, column)
            })
            .collect();
        let mut set = Vec::new();
        let mut keep: Vec<String> = Vec::new();
        for (name, column) in &columns {
            if column.stored == stored(name) {
                keep.push(column.stored.clone());
            } else {
                set.push((stored(name), Term::field(&column.stored, None)));
            }
        }
        let open = self.env.open && !patterns.is_empty();
        self.env.open = open;
        self.env.clock = false;
        let mut shown = Columns::default();
        for (name, column) in columns {
            let made = Column::made(&name, column.ty, column.one);
            shown.insert(name, made);
        }
        self.env.columns = shown;
        if every && open {
            let plan = if set.is_empty() { plan } else { plan.map(set) };
            return if plan_is_at(&plan) {
                plan.map(Vec::new())
            } else {
                plan
            };
        }
        keep.extend(self.carried.iter().cloned());
        let plan = plan.project(set, keep);
        if open {
            plan.with("keep_like", names_of(&like(&patterns)))
        } else {
            plan
        }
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
            final(self).aggs is None <==> old(self).aggs is None,
            final(self).s == old(self).s || keeps(*old(self), *final(self)),
            all_read(of@) && (old(self).env.open ==> says_all(of@)) ==> {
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
                        )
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
            return self.columns_boxed(plan, at, "drop", of);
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

    // unproved(pending #5242)
    #[verus_verify(external_body)]
    pub(super) fn rename(&mut self, plan: Plan, at: ByteSpan, clauses: &[Rename]) -> Plan {
        let mut set: Vec<(String, Term)> = Vec::new();
        let mut drop: Vec<String> = Vec::new();
        let mut now: Vec<(String, Column)> = Vec::new();
        for clause in clauses {
            let Some((old, new)) = &clause.names else {
                let args = self.texts(clauses.iter().map(|one| one.at));
                return self.boxed_stage(at, "rename", args, BoxRows::Any, vec![plan], None);
            };
            let from = now
                .iter()
                .position(|(name, _)| name == old)
                .map(|at| now.remove(at).1)
                .unwrap_or_else(|| self.env.column(old));
            drop.push(stored(old));
            if old == "@timestamp" {
                self.env.clock = false;
            }
            self.env.columns.remove(old);
            now.retain(|(name, _)| name != new);
            now.push((new.clone(), from));
        }
        for (name, from) in now {
            set.push((stored(&name), Term::field(&from.stored, None)));
            self.env
                .columns
                .insert(name.clone(), Column::made(&name, from.ty, from.one));
        }
        drop.retain(|name| set.iter().all(|(own, _)| own != name));
        drop.sort_unstable();
        drop.dedup();
        plan.map(set).with("drop", names_of(&drop))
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

/// One more column behind a list: it counts where the list has none of its name.
proof fn lemma_known_more(list: Seq<(String, Column)>, one: (String, Column))
    ensures
        known_of(list.push(one)) == if known_of(list).contains_key(one.0@) {
            known_of(list)
        } else {
            known_of(list).insert(one.0@, column_of(one.1))
        },
    decreases list.len(),
{
    let all = list.push(one);
    if list.len() == 0 {
        assert(all.drop_first() =~= list);
    } else {
        lemma_known_more(list.drop_first(), one);
        assert(all.drop_first() =~= list.drop_first().push(one));
    }
    assert(known_of(all) =~= if known_of(list).contains_key(one.0@) {
        known_of(list)
    } else {
        known_of(list).insert(one.0@, column_of(one.1))
    });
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
                assert forall|s: Text| texts_in(had).contains(s) implies texts_in(like@).contains(s) by {
                    let k = choose|k: int| 0 <= k < had.len() && texts_in(had)[k] == s;
                    assert(texts_in(like@)[k] == s);
                }
            }
        }
        i += 1;
    }
    proof! {
        assert forall|s: Text| texts_in(like@).contains(s) == said.contains(s) by {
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
    ) by {
        lemma_gives_drop(input, node, of, naming, h, cols, series, by, may);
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

} // verus!
