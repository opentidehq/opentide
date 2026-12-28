//! `SELECT`: the columns of a result, one row for each that it reads.
//!
//! What is proved: each row has the columns that `results` says, with their values, and,
//! without `*`, no others that a query could name; and what a later `LIMIT` sorts it by.
use opentide_core::ByteSpan;
use opentide_exabeam::statements::{Selected, Shows, Stage};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{World, visible};
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::decimal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value, one};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::column::names_of;
use super::column::{Column, Holds, Shown, before_name, field_among, last_named};
#[cfg(verus_keep_ghost)]
use super::given::{How, May, given, knows, lemma_given_dressed, lowers, sorts, then};
use super::glyphs::{is, lower, same, starts};
#[cfg(verus_keep_ghost)]
use super::later::{among, reads_later};
use super::later::{listed, read_later};
#[cfg(verus_keep_ghost)]
use super::meaning::{self, Asked, Named, field_of, value_of};
use super::names::{name_of, own_name, selected, shows_all};
use super::place::Lower;
#[cfg(verus_keep_ghost)]
use super::results::{self, Known, Row, Setting, asked_names};
#[cfg(verus_keep_ghost)]
use super::select_asked_told::*;
#[cfg(verus_keep_ghost)]
use super::select_before_told::*;
#[cfg(verus_keep_ghost)]
use super::select_each_told::*;
#[cfg(verus_keep_ghost)]
use super::select_node_told::*;
#[cfg(verus_keep_ghost)]
use super::select_rows_told::*;
#[cfg(verus_keep_ghost)]
use super::select_sort_told::*;
#[cfg(verus_keep_ghost)]
use super::select_told::*;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Argument, Boxed, Plan, Term, Why};
#[cfg(verus_keep_ghost)]
use crate::made::each;
#[cfg(verus_keep_ghost)]
use crate::told::worth;
use crate::words::{BoxRows, OnFailure};

/// A column of a result: what it is called, and the column that it is read from.
#[verus_verify]
pub struct Listed {
    /// Its name, or one of the module's own where no page gives one.
    pub name: String,
    /// Where it is read.
    pub from: Column,
}

verus! {

/// What each column that a plan sets has on a row.
#[cfg(verus_keep_ghost)]
pub type Wants = Seq<spec_fn(Asked) -> Value>;

/// Which columns a `*` may have one of the same name beside.
pub open spec fn beside_of(star: bool, aliased: Seq<bool>) -> Seq<bool> {
    Seq::new(aliased.len(), |k: int| star && aliased[k])
}

/// What a column is listed as: its name, else one of the module's own.
pub open spec fn listed_name(q: Asked, columns: Seq<Selected>, i: int) -> Text {
    match results::name_of(q, columns, i) {
        Some(name) => name,
        None => seq!['$', 'f'] + decimal(i as nat),
    }
}

/// Where a column that is listed under this name is read.
pub open spec fn listed_from(q: Asked, columns: Seq<Selected>, i: int, name: Text) -> Named {
    match (columns[i].shows, columns[i].alias) {
        (Shows::Field(written), _) => field_of(q, written@),
        (_, Some(alias)) => field_of(q, alias@),
        _ => Named { name, holds: Holds::Text, unsaid: None, other: None },
    }
}

/// Whether no two of some columns have one name, in any case.
pub open spec fn apart(out: Seq<Listed>) -> bool {
    forall|i: int, j: int|
        0 <= i < j < out.len() ==> meaning::lower((#[trigger] out[i]).name@) != meaning::lower(
            (#[trigger] out[j]).name@,
        )
}

/// What a column has in a row of the result: what it is read from, or, where `*` has a
/// column of its name too (`beside`), perhaps what the rows had.
pub open spec fn shown_value(q: Asked, one: Listed, beside: bool) -> Value {
    if beside {
        results::kept_beside(q, one.name@, value_of(q, one.from.means()))
    } else {
        value_of(q, one.from.means())
    }
}

/// Of `n` columns, that `*` puts none beside the columns of the rows.
pub open spec fn none_beside(n: nat) -> Seq<bool> {
    Seq::new(n, |k: int| false)
}

/// The value that a column of the result is to have.
pub open spec fn column_want(one: Listed, beside: bool) -> spec_fn(Asked) -> Value {
    |q: Asked| shown_value(q, one, beside)
}

/// The value of a field of the rows.
pub open spec fn read_want(of: Named) -> spec_fn(Asked) -> Value {
    |q: Asked| value_of(q, of)
}

/// Whether a term that a `map` sets has, wherever it is read, the value that is wanted.
pub open spec fn is_set(of: Lower<'_, '_>, set: Term, want: spec_fn(Asked) -> Value) -> bool {
    forall|q: Asked, w: World, s: Scope| #[trigger]
        of.on_row(q, w, s) ==> exists|x: Value| #[trigger] worth(w, set, s, x) && one(x) == want(q)
}

/// Whether a column may stay as the rows have it.
pub open spec fn keeps(of: Lower<'_, '_>, one: Listed, beside: bool) -> bool {
    &&& one.from.unsaid is None
    &&& one.from.other is None
    &&& one.name@ == one.from.name@
    &&& !one.name@.contains('.')
    &&& forall|q: Asked|
        q.shown == names_of(of.shown.names@) && q.closed == of.shown.closed && q.before
            == super::column::before_of(of.shown.before) ==> value_of(q, one.from.means())
            == #[trigger] shown_value(q, one, beside)
}

/// Whether a name is that of one of the first `n` columns.
pub open spec fn name_among(out: Seq<Listed>, n: int, name: Text) -> bool {
    exists|k: int| 0 <= k < n && name == (#[trigger] out[k]).name@
}

/// Whether these set and keep the first `n` columns, `wants` saying what each term is to
/// have.
pub open spec fn projected(
    of: Lower<'_, '_>,
    out: Seq<Listed>,
    beside: Seq<bool>,
    n: int,
    set: Seq<(String, Term)>,
    wants: Seq<spec_fn(Asked) -> Value>,
    keep: Seq<String>,
) -> bool {
    &&& wants.len() == set.len()
    &&& forall|p: int|
        0 <= p < set.len() ==> is_set(of, (#[trigger] set[p]).1, wants[p]) && exists|k: int|
            0 <= k < n && set[p].0@ == (#[trigger] out[k]).name@ && wants[p] == column_want(
                out[k],
                beside[k],
            )
    &&& forall|p: int, r: int|
        0 <= p < r < set.len() ==> (#[trigger] set[p]).0@ != (#[trigger] set[r]).0@
    &&& forall|j: int| 0 <= j < keep.len() ==> name_among(out, n, (#[trigger] keep[j])@)
    &&& forall|k: int|
        0 <= k < n ==> (exists|p: int|
            0 <= p < set.len() && (#[trigger] set[p]).0@ == (#[trigger] out[k]).name@) || (keeps(
            of,
            out[k],
            beside[k],
        ) && exists|j: int| 0 <= j < keep.len() && (#[trigger] keep[j])@ == out[k].name@)
}

} // verus!

/// The place of the column of this name, in any case, where there is one.
#[verus_spec(r =>
    ensures
        match r {
            Some(i) => i < out@.len() && meaning::lower(out@[i as int].name@) == meaning::lower(name@)
                && forall|j: int| 0 <= j < i ==> meaning::lower((#[trigger] out@[j]).name@) != meaning::lower(name@),
            None => forall|j: int| 0 <= j < out@.len() ==> meaning::lower((#[trigger] out@[j]).name@) != meaning::lower(name@),
        },
)]
pub fn called(out: &[Listed], name: &str) -> Option<usize> {
    let small = lower(name);
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= out@.len(),
            small@ == meaning::lower(name@),
            forall|j: int| 0 <= j < i ==> meaning::lower((#[trigger] out@[j]).name@) != meaning::lower(name@),
        decreases out@.len() - i,
    ))]
    while i < out.len() {
        if is(&out[i].name, &small) {
            return Some(i);
        }
        i += 1;
    }
    None
}

/// The same for a name of a query. A name that begins with `$` is the module's own,
/// which no query has: a column that no page names is not found by it.
#[verus_spec(r =>
    ensures
        match r {
            Some(i) => !meaning::starts(name@, "$"@) && i < out@.len()
                && meaning::lower(out@[i as int].name@) == meaning::lower(name@),
            None => meaning::starts(name@, "$"@)
                || forall|j: int| 0 <= j < out@.len() ==> meaning::lower((#[trigger] out@[j]).name@) != meaning::lower(name@),
        },
)]
fn called_in_query(out: &[Listed], name: &str) -> Option<usize> {
    if starts(name, "$") {
        None
    } else {
        called(out, name)
    }
}

/// The place of a column that is read from this one, where there is one.
#[verus_spec(r =>
    ensures
        r matches Some(i) ==> i < out@.len() && out@[i as int].from.unsaid is None
            && out@[i as int].from.other is None && out@[i as int].from.name@ == from.name@,
)]
pub fn read_from(out: &[Listed], from: &Column) -> Option<usize> {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= out@.len(),
        decreases out@.len() - i,
    ))]
    while i < out.len() {
        let read = &out[i].from;
        if read.unsaid.is_none() && read.other.is_none() && same(&read.name, &from.name) {
            return Some(i);
        }
        i += 1;
    }
    None
}

/// Whether two columns read the same of every row.
#[verus_spec(r =>
    ensures
        r ==> forall|q: Asked| #[trigger] value_of(q, a.means()) == value_of(q, b.means()),
)]
fn reads_alike(a: &Column, b: &Column) -> bool {
    match (&a.unsaid, &b.unsaid) {
        (Some(a), Some(b)) => same(&a.id, &b.id),
        (None, None) => a.other.is_none() && b.other.is_none() && same(&a.name, &b.name),
        _ => false,
    }
}

/// Whether a column of the result is one of the rows that it is made of, as it is. The
/// `keep` of a `map` takes columns, so not a value inside one, as `a.b` may be.
#[verus_spec(r =>
    ensures
        r == (of.from.unsaid is None && of.from.other is None && of.name@ == of.from.name@
            && !of.name@.contains('.')),
)]
fn stays(of: &Listed) -> bool {
    let from = &of.from;
    from.unsaid.is_none()
        && from.other.is_none()
        && same(&of.name, &from.name)
        && !has_dot(&of.name)
}

/// Whether a name has a dot.
#[verus_spec(r => ensures r == name@.contains('.'))]
fn has_dot(name: &str) -> bool {
    let all = super::glyphs::characters(name);
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= all@.len(),
            all@ == name@,
            forall|j: int| 0 <= j < i ==> #[trigger] all@[j] != '.',
        decreases all@.len() - i,
    ))]
    while i < all.len() {
        if all[i] == '.' {
            return true;
        }
        i += 1;
    }
    false
}

/// The columns that a projection sets and those that it keeps.
#[verus_verify]
pub struct Made {
    /// Those with a value of their own.
    pub set: Vec<(String, Term)>,
    /// Those that stay as they are.
    pub keep: Vec<String>,
}

#[verus_verify]
impl Lower<'_, '_> {
    /// The columns of a result, but for functions of rows, each name once, and whether
    /// `AS` names each.
    #[verus_spec(r =>
        ensures
            r.1@.len() == r.0@.len(),
            exists|src: Seq<int>| #[trigger] read(*self, columns@, r.0@, r.1@, src, columns@.len() as int),
    )]
    fn read_columns(&self, columns: &[Selected]) -> (Vec<Listed>, Vec<bool>) {
        let mut out: Vec<Listed> = Vec::new();
        let mut aliased = Vec::new();
        let mut i = 0;
        proof_decl! { let ghost mut src = Seq::<int>::empty(); }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= columns@.len(),
                read(*self, columns@, out@, aliased@, src, i as int),
            decreases columns@.len() - i,
        ))]
        while i < columns.len() {
            proof_decl! { let ghost (before, named, from) = (out@, aliased@, src); }
            proof! {
                if columns@[i as int].shows is Star {
                    lemma_read_star(*self, columns@, before, named, from, i as int);
                }
            }
            if !matches!(columns[i].shows, Shows::Star) {
                let one = self.column_of(columns, i);
                proof_decl! { let ghost made = one; }
                let is_new = called(&out, &one.name).is_none();
                proof! {
                    if !is_new {
                        lemma_read_again(*self, columns@, before, named, from, i as int, made);
                    }
                }
                if is_new {
                    out.push(one);
                    aliased.push(columns[i].alias.is_some());
                    proof! {
                        lemma_read_new(*self, columns@, before, named, from, i as int, made);
                        src = src.push(i as int);
                    }
                }
            }
            i += 1;
        }
        (out, aliased)
    }

    /// One of them.
    #[verus_spec(r =>
        requires
            i < columns@.len(),
        ensures
            forall|k: Known| #[trigger] knows(*self.shown, k) ==> r.name@ == listed_name(asked_names(k), columns@, i as int),
            forall|q: Asked| q.shown == names_of(self.shown.names@) && q.closed == self.shown.closed && q.before == super::column::before_of(self.shown.before)
                ==> #[trigger] listed_from(q, columns@, i as int, r.name@) == r.from.means(),
    )]
    pub fn column_of(&self, columns: &[Selected], i: usize) -> Listed {
        let name = match name_of(self.shown, columns, i) {
            Some(name) => name,
            None => own_name('f', i),
        };
        let from = match (&columns[i].shows, &columns[i].alias) {
            (Shows::Field(written), _) => self.shown.column(written),
            (_, Some(alias)) => self.shown.column(alias),
            _ => Column::new(name.clone(), Holds::Text),
        };
        Listed { name, from }
    }

    /// What a projection does with one column. With `star` the result has the columns of
    /// the rows too, and `aliased` says that `AS` names this one, so that it may have
    /// the name of one of those.
    #[verus_spec(
        ensures
            ({
                let beside = star && aliased;
                ||| final(made).set@ == old(made).set@ && final(made).keep@.len() == old(made).keep@.len() + 1
                        && final(made).keep@.drop_last() == old(made).keep@
                        && final(made).keep@.last()@ == of.name@ && keeps(*self, *of, beside)
                ||| final(made).keep@ == old(made).keep@ && final(made).set@.len() == old(made).set@.len() + 1
                        && final(made).set@.drop_last() == old(made).set@
                        && final(made).set@.last().0@ == of.name@
                        && is_set(*self, final(made).set@.last().1, column_want(*of, beside))
            }),
    )]
    fn set_or_keep(&self, of: &Listed, star: bool, aliased: bool, made: &mut Made) {
        let name = of.name.clone();
        // Where reading the name of a column reads what it is read from, it is all one
        // whether `*` has a column of that name beside it.
        let there = self.shown.column(&of.name);
        let alike = star && reads_alike(&there, &of.from);
        let beside = star && (aliased || alike);
        proof_decl! { let ghost (set, keep) = (made.set@, made.keep@); }
        if stays(of) && (alike || !beside) {
            proof! { lemma_keeps(*self, *of, there, star && aliased); }
            made.keep.push(name);
            proof! { assert(made.keep@.drop_last() =~= keep); }
        } else {
            let read = of.from.term();
            proof_decl! { let ghost own = read; }
            let value = self.beside_star(beside, &name, read);
            proof! {
                lemma_sets_listed(*self, *of, there, own, value, beside, star && aliased);
            }
            made.set.push((name, value));
            proof! { assert(made.set@.drop_last() =~= set); }
        }
    }

    /// What a projection to these columns sets and keeps.
    #[verus_spec(r =>
        ensures
            !star && apart(out@) ==> exists|wants: Seq<spec_fn(Asked) -> Value>| #[trigger]
                projected(*self, out@, none_beside(out@.len()), out@.len() as int, r.set@, wants, r.keep@),
    )]
    pub fn made(&self, out: &[Listed], star: bool) -> Made {
        let mut made = Made {
            set: Vec::new(),
            keep: Vec::new(),
        };
        let mut i = 0;
        proof_decl! { let ghost beside = none_beside(out@.len()); }
        proof_decl! { let ghost mut wants = Seq::<spec_fn(Asked) -> Value>::empty(); }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= out@.len(),
                beside == none_beside(out@.len()),
                !star && apart(out@) ==> projected(*self, out@, beside, i as int, made.set@, wants, made.keep@),
            decreases out@.len() - i,
        ))]
        while i < out.len() {
            proof_decl! { let ghost (set, keep) = (made.set@, made.keep@); }
            self.set_or_keep(&out[i], star, false, &mut made);
            proof! {
                if !star && apart(out@) {
                    wants = lemma_projected_step(*self, out@, beside, i as int, set, wants, keep, made.set@, made.keep@);
                }
            }
            i += 1;
        }
        made
    }

    /// What the `map` of `each_row` sets and keeps: as `made`, with the columns that
    /// `AS` names.
    #[verus_spec(r =>
        requires
            aliased@.len() == out@.len(),
            apart(out@),
        ensures
            exists|wants: Seq<spec_fn(Asked) -> Value>| #[trigger]
                projected(*self, out@, beside_of(star, aliased@), out@.len() as int, r.set@, wants, r.keep@),
    )]
    fn made_beside(&self, out: &[Listed], aliased: &[bool], star: bool) -> Made {
        let mut made = Made {
            set: Vec::new(),
            keep: Vec::new(),
        };
        let mut i = 0;
        proof_decl! { let ghost beside = beside_of(star, aliased@); }
        proof_decl! { let ghost mut wants = Seq::<spec_fn(Asked) -> Value>::empty(); }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= out@.len(),
                aliased@.len() == out@.len(),
                beside == beside_of(star, aliased@),
                apart(out@),
                projected(*self, out@, beside, i as int, made.set@, wants, made.keep@),
            decreases out@.len() - i,
        ))]
        while i < out.len() {
            proof_decl! { let ghost (set, keep) = (made.set@, made.keep@); }
            self.set_or_keep(&out[i], star, aliased[i], &mut made);
            proof! {
                wants = lemma_projected_step(*self, out@, beside, i as int, set, wants, keep, made.set@, made.keep@);
            }
            i += 1;
        }
        made
    }

    /// The rows of a `SELECT` that shows each row that it reads, and the columns that
    /// `ORDER-BY` sorts them by. `shown` has the names of the extractions. `behind` are
    /// the stages that read the rows, where each row hands on to them what it does not
    /// show of the one that it is made of; else there are none.
    #[verus_spec(r =>
        requires
            behind@.len() > 0 ==> !results::shows_all(columns@),
        ensures
            r.1@.len() == order@.len(),
            forall|how: How, by: Seq<Named>, may: May, k: Known, of: opentide_exabeam::statements::Statement, later: Seq<Stage>|
                #![trigger given(plan.formal(), how, by, may), knows(*self.shown, k), results::carries(k, of, later)]
                given(plan.formal(), how, by, may) && knows(*self.shown, k) && lowers(*self, how)
                    && results::carries(k, of, later) == (behind@.len() > 0) && (behind@.len() > 0 ==> later == behind@)
                    && results::listed_columns(of) == Some(columns@) && results::order_fields(of) == order@
                    && !results::groups(of) && ((of.select matches Some(select) && select.distinct) ==> results::shows_all(columns@))
                    && !results::clash(asked_names(k), columns@) && !results::has_own_name(asked_names(k), columns@)
                    ==> given(r.0.formal(), how, sorts(r.1@), then(may, |s: Setting, before: Seq<Row>, out: Seq<Row>|
                        results::is_selected(s, k, of, columns@, later, before, out))),
    )]
    pub fn each_row(
        &self,
        plan: Plan,
        columns: &[Selected],
        order: &[(String, Option<bool>)],
        at: ByteSpan,
        behind: &[Stage],
    ) -> (Plan, Vec<Column>) {
        let star = shows_all(columns);
        let (out, aliased) = self.read_columns(columns);
        proof_decl! {
            let ghost src = choose|src: Seq<int>| #[trigger] read(*self, columns@, out@, aliased@, src, columns@.len() as int);
        }
        let mut made = self.made_beside(&out, &aliased, star);
        proof_decl! {
            let ghost beside = beside_of(star, aliased@);
            let ghost wants = choose|wants: Seq<spec_fn(Asked) -> Value>| #[trigger]
                projected(*self, out@, beside, out@.len() as int, made.set@, wants, made.keep@);
        }
        let after = selected(self.shown, columns, false);
        proof_decl! { let ghost (set, kept, first) = (made.set@, made.keep@, wants); }
        proof! { lemma_sorted_start(*self, out@, beside, set, wants, kept); }
        proof_with! { Ghost(first) }
        let by = self.sorted_by_columns(&out, order, star, &after, &mut made.set);
        proof_decl! {
            let ghost sorted = choose|wants: Seq<spec_fn(Asked) -> Value>| #[trigger]
                sorting(*self, out@, set, first, order@.len() as int, made.set@, wants)
                    && sorted_as(*self, out@, order@, star, after, by@, made.set@, wants);
        }
        proof_decl! { let ghost own = made.set@; }
        proof_decl! { let ghost mut cols = Seq::<Text>::empty(); }
        if !behind.is_empty() {
            self.carry_before(&after, behind, &mut made.set);
            proof! {
                cols = choose|cols: Seq<Text>| #[trigger]
                    hands_on(*self, names_of(after.names@), behind@, cols, own, made.set@);
            }
        }
        proof! {
            if behind@.len() == 0 {
                assert(made.set@.take(own.len() as int) =~= own);
            }
        }
        proof_decl! { let ghost (input, entries, names) = (plan.formal(), made.set@, made.keep@); }
        let mapped = if star {
            plan.map(made.set)
        } else {
            plan.project(made.set, made.keep)
        };
        proof_decl! { let ghost node = mapped.formal(); }
        let placed = mapped.at(self.s.place(at), self.s.via());
        proof_decl! { let ghost dressed = placed.formal(); }
        let r = self.nameless(placed, &out, at);
        proof! {
            assert(beside =~= Seq::new(out@.len(), |m: int| star && aliased@[m]));
            lemma_each_row_all(
                *self, columns@, order@, out@, aliased@, src, set, first, kept, own, sorted,
                names, after, by@, input, node, dressed, r.formal(), behind@, cols, entries,
            );
        }
        (r, by)
    }

    /// The columns that `ORDER-BY` sorts the rows of `each_row` by, `set` having those of
    /// the result and getting the ones that only the order reads.
    #[verus_spec(r =>
        with Ghost(first): Ghost<Wants>
        requires
            apart(out@),
            sorting(*self, out@, old(set)@, first, 0, old(set)@, first),
        ensures
            r@.len() == order@.len(),
            exists|wants: Seq<spec_fn(Asked) -> Value>| #[trigger]
                sorting(*self, out@, old(set)@, first, order@.len() as int, final(set)@, wants)
                    && sorted_as(*self, out@, order@, star, *after, r@, final(set)@, wants),
    )]
    fn sorted_by_columns(
        &self,
        out: &[Listed],
        order: &[(String, Option<bool>)],
        star: bool,
        after: &Shown,
        set: &mut Vec<(String, Term)>,
    ) -> Vec<Column> {
        let mut by: Vec<Column> = Vec::new();
        proof_decl! {
            let ghost start = set@;
            let ghost mut wants = first;
        }
        let mut n = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                n <= order@.len(),
                by@.len() == n,
                apart(out@),
                sorting(*self, out@, start, first, n as int, set@, wants),
                star ==> forall|m: int| 0 <= m < n ==> read_after(*after, order@[m].0@, (#[trigger] by@[m]).means()),
                !star ==> forall|m: int| 0 <= m < n ==> sorts_by(*self, out@, order@[m].0@, (#[trigger] by@[m]).means(), set@, wants),
            decreases order@.len() - n,
        ))]
        while n < order.len() {
            let name = &order[n].0;
            proof_decl! { let ghost (had, wanted, then_by) = (set@, wants, by@); }
            if star {
                by.push(after.column(name));
                proof! { lemma_sorting_more(*self, out@, start, first, n as int, had, wants); }
            } else if let Some(i) = called_in_query(out, name) {
                by.push(Column::new(out[i].name.clone(), out[i].from.holds));
                proof! {
                    lemma_sorting_more(*self, out@, start, first, n as int, had, wants);
                    lemma_sorts_called(*self, out@, name@, i as int, by@.last().means(), set@, wants);
                }
            } else {
                let from = self.shown.column(name);
                proof_decl! { let ghost read = from; }
                let column = self.carried(out, from, n, set);
                proof! {
                    wants = lemma_sorts_carried(*self, out@, start, first, name@, n as nat, read, column, had, wanted, set@);
                }
                by.push(column);
            }
            proof! {
                assert forall|m: int| 0 <= m < n && !star implies sorts_by(*self, out@, order@[m].0@, (#[trigger] by@[m]).means(), set@, wants) by {
                    assert(by@[m] == then_by[m]);
                    lemma_sorts_more(*self, out@, order@[m].0@, by@[m].means(), had, wanted, set@, wants);
                }
                assert forall|m: int| 0 <= m < n && star implies read_after(*after, order@[m].0@, (#[trigger] by@[m]).means()) by {
                    assert(by@[m] == then_by[m]);
                }
            }
            n += 1;
        }
        proof! { assert(sorted_as(*self, out@, order@, star, *after, by@, set@, wants)); }
        by
    }

    /// A column that a result does not show and is sorted by: where another one is read
    /// from it, that one, else one of the module's own. What no page says of a read is
    /// the same wherever it is read. Which of two columns it is, a row says.
    #[verus_spec(r =>
        ensures
            from.unsaid is Some ==> r.means() == from.means() && final(set)@ == old(set)@,
            from.unsaid is None ==> {
                ||| final(set)@ == old(set)@ && from.other is None && exists|k: int| 0 <= k < out@.len() && (#[trigger] out@[k]).from.unsaid is None
                        && out@[k].from.other is None && out@[k].from.name@ == from.name@
                        && r.means() == (Named { name: out@[k].name@, holds: from.holds, unsaid: None, other: None })
                ||| r.means() == (Named { name: seq!['$', 's'] + decimal(n as nat), holds: from.holds, unsaid: None, other: None })
                        && final(set)@.len() == old(set)@.len() + 1 && final(set)@.drop_last() == old(set)@
                        && final(set)@.last().0@ == r.name@ && is_set(*self, final(set)@.last().1, read_want(from.means()))
            },
    )]
    pub fn carried(
        &self,
        out: &[Listed],
        from: Column,
        n: usize,
        set: &mut Vec<(String, Term)>,
    ) -> Column {
        if from.unsaid.is_some() {
            return from;
        }
        #[cfg_attr(
            not(verus_keep_ghost),
            expect(clippy::collapsible_if, reason = "Verus takes no let-chains")
        )]
        if from.other.is_none() {
            if let Some(i) = read_from(out, &from) {
                return Column::new(out[i].name.clone(), from.holds);
            }
        }
        let name = own_name('s', n);
        let read = from.term();
        proof! { lemma_is_read(*self, read, from); }
        proof_decl! { let ghost before = set@; }
        set.push((name.clone(), read));
        proof! { assert(set@.drop_last() =~= before); }
        Column::new(name, from.holds)
    }

    /// Sets the columns that hand on, for the stages `behind`, each field of the rows that
    /// is read that they name and the result, whose names `after` has, does not.
    #[verus_spec(
        ensures
            exists|cols: Seq<Text>| #[trigger]
                hands_on(*self, names_of(after.names@), behind@, cols, old(set)@, final(set)@),
    )]
    fn carry_before(&self, after: &Shown, behind: &[Stage], set: &mut Vec<(String, Term)>) {
        let read = read_later(behind);
        let mut handed: Vec<String> = Vec::new();
        let mut i = 0;
        proof_decl! {
            let ghost had = set@;
            let ghost mut cols = Seq::<Text>::empty();
        }
        proof! {
            assert(cols =~= handed@.map_values(|name: String| name@));
            assert(set@.take(had.len() as int) =~= had);
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= read@.len(),
                cols == handed@.map_values(|name: String| name@),
                cols.no_duplicates(),
                with_before(cols, had, set@),
                forall|m: int| 0 <= m < cols.len() ==> is_set(*self, (#[trigger] set@[had.len() + m]).1, want_column(cols[m])),
                forall|m: int| 0 <= m < i ==> meaning::last_named(names_of(after.names@), meaning::lower((#[trigger] read@[m])@)) is None
                    ==> cols.contains(meaning::field_among(names_of(self.shown.names@), read@[m]@).name),
            decreases read@.len() - i,
        ))]
        while i < read.len() {
            let name = &read[i];
            if last_named(&after.names, name).is_none() {
                let of = field_among(&self.shown.names, name);
                if listed(&handed, &of.name) {
                    proof! {
                        let p = choose|p: int| 0 <= p < handed@.len() && (#[trigger] handed@[p])@ == of.name@;
                        assert(cols[p] == of.name@);
                    }
                } else {
                    let from = Column::new(of.name.clone(), of.holds);
                    let value = from.term();
                    proof_decl! { let ghost (was, then_set) = (cols, set@); }
                    proof! { lemma_column_set(*self, value, from); }
                    set.push((before_name(&of.name), value));
                    handed.push(of.name);
                    proof! {
                        let one = from.name@;
                        cols = was.push(one);
                        assert(cols =~= handed@.map_values(|name: String| name@));
                        assert(set@.drop_last() =~= then_set);
                        lemma_handed_more(*self, had, then_set, set@, was, one);
                    }
                    proof! {
                        assert forall|m: int| 0 <= m < i && meaning::last_named(names_of(after.names@), meaning::lower((#[trigger] read@[m])@)) is None
                            implies cols.contains(meaning::field_among(names_of(self.shown.names@), read@[m]@).name) by {
                            let x = meaning::field_among(names_of(self.shown.names@), read@[m]@).name;
                            assert(was.contains(x));
                            let p = choose|p: int| 0 <= p < was.len() && was[p] == x;
                            assert(cols[p] == x);
                        }
                        assert(cols[was.len() as int] == from.name@);
                    }
                }
            }
            i += 1;
        }
        proof! {
            assert forall|k: Known, left: Known| #![trigger knows(*self.shown, k), handed_on(cols, k, left, behind@)]
                knows(*self.shown, k) && left.shown == names_of(after.names@) implies handed_on(cols, k, left, behind@) by {
                assert forall|name: Text| #[trigger] reads_later(behind@, name) && meaning::last_named(left.shown, meaning::lower(name)) is None
                    implies cols.contains(meaning::field_among(k.shown, name).name) by {
                    assert(among(read@, name));
                    let m = choose|m: int| 0 <= m < read@.len() && (#[trigger] read@[m])@ == name;
                }
            }
            assert(hands_on(*self, names_of(after.names@), behind@, cols, had, set@));
        }
    }

    /// The columns that no page names are there, and nobody says what they are called: a
    /// box that may name them sets a column of its own alone, so the rows stay.
    #[verus_spec(r =>
        ensures
            forall|how: How, by: Seq<Named>, may: May|
                #[trigger] given(plan.formal(), how, by, may) && lowers(*self, how)
                    ==> given(r.formal(), how, by, then(may, renaming(by))),
    )]
    pub fn nameless(&self, plan: Plan, out: &[Listed], at: ByteSpan) -> Plan {
        let mut hidden = Vec::new();
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= out@.len(),
                forall|p: int| 0 <= p < hidden@.len() ==> is_column_read(#[trigger] hidden@[p]),
            decreases out@.len() - i,
        ))]
        while i < out.len() {
            if starts(&out[i].name, "$f") {
                let column = Term::field(&out[i].name, None);
                hidden.push(Argument::Of(column));
            }
            i += 1;
        }
        if hidden.is_empty() {
            proof_decl! { let ghost node = plan.formal(); }
            proof! {
                assert forall|how: How, by: Seq<Named>, may: May| #[trigger] given(node, how, by, may)
                    implies given(node, how, by, then(may, renaming(by))) by {
                    lemma_given_unrenamed(node, how, by, may);
                }
            }
            return plan;
        }
        let mut of = Boxed::new("column name", Why::Unresolved, hidden);
        // A name that nobody says leaves the row as it is: it does not fail the search.
        of.on_failure = Some(OnFailure::Missing);
        proof_decl! { let ghost (input, asked) = (plan.formal(), of); }
        let inputs = vec![plan];
        proof_decl! { let ghost listed = inputs@; }
        let names = vec!["$names".to_owned()];
        proof_decl! { let ghost cols = names@; }
        let boxed = Plan::boxed(of, inputs, BoxRows::Each).sets(names);
        proof_decl! { let ghost node = boxed.formal(); }
        proof! { assert(each(listed)->List_0 =~= seq![input]); }
        let r = boxed.at(self.s.place(at), self.s.via());
        proof! {
            assert forall|how: How, by: Seq<Named>, may: May| #[trigger] given(input, how, by, may)
                implies given(r.formal(), how, by, then(may, renaming(by))) by {
                lemma_boxed_names(asked, cols, input, node, how, by, may);
                lemma_given_dressed(r.formal(), node, how, by, then(may, renaming(by)));
            }
        }
        r
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::session::Session;

    fn listed(name: &str, read: &str) -> Listed {
        Listed {
            name: name.to_owned(),
            from: Column::new(read.to_owned(), Holds::Text),
        }
    }

    #[test]
    fn a_column_is_found_by_its_name_in_any_case_and_by_what_it_reads() {
        let out = [listed("Who", "user"), listed("host", "host")];
        assert_eq!(called(&out, "who"), Some(0));
        assert_eq!(called_in_query(&out, "who"), Some(0));
        assert_eq!(called_in_query(&[listed("$f0", "$f0")], "$f0"), None);
        assert_eq!(called(&out, "HOST"), Some(1));
        assert_eq!(called(&out, "user"), None);
        assert_eq!(read_from(&out, &out[0].from), Some(0));
        // A column of another case is another one of a row.
        let other = Column::new("User".to_owned(), Holds::Text);
        assert_eq!(read_from(&out, &other), None);
    }

    /// The `keep` of a `map` takes columns, not a value inside one.
    #[test]
    fn a_column_stays_only_as_itself_and_without_a_dot() {
        assert!(stays(&listed("user", "user")));
        assert!(!stays(&listed("who", "user")));
        assert!(!stays(&listed("a.b", "a.b")));
        assert!(has_dot("a.b") && has_dot(".") && !has_dot("ab") && !has_dot(""));
    }

    /// Where no page says which of two columns a read is of, only the row says: it is
    /// not read from another column, nor kept as it is.
    #[test]
    fn a_read_of_one_of_two_columns_is_alike_to_none() {
        let either = || Column::new("user".to_owned(), Holds::Text).or("alias_in_where", "who");
        let of = Listed {
            name: "user".to_owned(),
            from: either(),
        };
        assert!(!stays(&of));
        let out = [of, listed("host", "host")];
        let plain = Column::new("user".to_owned(), Holds::Text);
        assert_eq!(read_from(&out, &plain), None);
        assert!(!reads_alike(&either(), &either()));
        assert!(!reads_alike(&plain, &either()));
        assert!(reads_alike(&out[1].from, &out[1].from));
    }

    #[test]
    fn a_column_that_only_a_sort_reads_is_carried_once() {
        let profile = super::super::profile().unwrap();
        let session = Session::new(profile, "q");
        let shown = Shown::of_events();
        let lower = Lower {
            s: &session,
            query: "q",
            each: None,
            shown: &shown,
        };
        let out = [listed("who", "user")];
        let mut set = Vec::new();
        let mut carried = |read: &str| {
            let from = Column::new(read.to_owned(), Holds::Text);
            let by = lower.carried(&out, from, 2, &mut set);
            (by.name, set.len())
        };
        // What another column shows is read from there.
        assert_eq!(carried("user"), ("who".to_owned(), 0));
        assert_eq!(carried("host"), ("$s2".to_owned(), 1));
        // What no page says of a read is not set aside.
        let unsaid = Column::unsaid("host", "not_selected");
        let by = lower.carried(&out, unsaid, 3, &mut set);
        assert_eq!((by.name.as_str(), set.len()), ("host", 1));
        assert!(by.unsaid.is_some());
        // One of two columns gets one of the module's own, whatever another one shows.
        let either = Column::new("user".to_owned(), Holds::Text).or("alias_in_where", "who");
        let by = lower.carried(&out, either, 4, &mut set);
        assert_eq!((by.name.as_str(), set.len()), ("$s4", 2));
    }
}
