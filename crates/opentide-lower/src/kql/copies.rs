//! Which columns still have their lists, and which are copies of another. A list
//! of one in a column reads as its element, so `project f=d` gives `f` the element
//! where Kusto gives it the list, and only `d` still has the list. `mv-expand f`
//! has to read `d`: a copy knows its column, and one that the query takes away
//! stays in the rows until the last `mv-expand` that reads a copy of it. `mv-apply`
//! asks besides whether a column has its list: an element that was a list of one
//! is one row, even where it is a bag.
//!
//! Verus: pending #5243

use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;

use vstd::prelude::*;

use super::aggregate::aggregate_title;
use super::as_list::keeps_its_lists;
use super::convert::is_exact;
use super::rows::row_of;
use super::scalar::{looks, searches, writes_text};
#[cfg(verus_keep_ghost)]
use super::staged::{expands, lemma_expands};
use super::tabular::field_of;
use super::tree::{
    Argument, Body, Call, Does, Expand, Expr, Function, Gives, Item, Name, Of, Primary, Query,
    Says, Set, Source, Stage, Stands, Tabular, Union,
};
use super::types::{Table, Type};
use crate::form::{Term, under};
use crate::profile::Profile;
use opentide_core::ByteSpan;
use opentide_kql::Catalog;

/// What a stage gives a column.
#[verus_verify]
pub(super) enum Gets {
    /// What the column of this name has.
    Copy(String),
    /// A value of which a list of one is told from its element, and so in its elements.
    List,
    /// The same of the value itself, not of what is in it: a list of one among its
    /// elements may have been read as its element.
    Top,
    /// Any other value.
    Value,
}

/// The columns whose lists some stage makes rows of, where one does.
pub(super) type Wanted = Option<Rc<BTreeSet<String>>>;

/// What is known of the lists and the copies among a table's columns.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Default, Clone)]
pub(super) struct Copies {
    /// Each copy, with the column that has the value as it came.
    of: Vec<(String, String)>,
    /// The columns that are in the rows for their copies alone: the query has no
    /// such column any more.
    kept: Vec<String>,
    /// The columns whose lists a later stage makes rows of; `None` where no stage does.
    wanted: Wanted,
    /// Whether a column has its lists as they came, but for those in `others`.
    /// Nothing is known of most tables, and then it is said to have none.
    lists: bool,
    /// The columns of which the opposite holds.
    others: BTreeSet<String>,
    /// The columns that have their own list and not those in their elements.
    top: BTreeSet<String>,
}

verus! {

impl Copies {
    /// Whether no column is in the rows for its copies alone, and no stage wants one there.
    pub(in crate::kql) closed spec fn keeps_none(self) -> bool {
        self.kept@.len() == 0 && self.wanted is None
    }
}

} // verus!

#[verus_verify]
impl Copies {
    /// Of a table of which nothing is known.
    #[verus_spec(r =>
        ensures
            r.keeps_none(),
    )]
    pub(super) fn none() -> Self {
        Self {
            of: Vec::new(),
            kept: Vec::new(),
            wanted: None,
            lists: false,
            others: BTreeSet::new(),
            top: BTreeSet::new(),
        }
    }

    /// Of a table as it came: every column has its lists.
    #[verus_spec(r =>
        ensures
            r.keeps_none(),
    )]
    pub(super) fn of_source() -> Self {
        Self {
            lists: true,
            ..Self::none()
        }
    }

    /// The same again, for another place that reads the table.
    #[verus_spec(r =>
        ensures
            r.keeps_none() == self.keeps_none(),
    )]
    pub(super) fn again(&self) -> Self {
        let kept = if self.kept.is_empty() {
            Vec::new()
        } else {
            self.kept.clone()
        };
        Self {
            of: self.of.clone(),
            kept,
            wanted: match &self.wanted {
                Some(of) => Some(Rc::clone(of)),
                None => None,
            },
            lists: self.lists,
            others: self.others.clone(),
            top: self.top.clone(),
        }
    }

    /// Of two tables beside each other, as a `join` puts them: the first `ours` of the
    /// columns are the left's, and the others the right's, by their names after it.
    /// `names` are the new names of the right's.
    #[verus_spec(r =>
        ensures
            r.keeps_none(),
    )]
    pub(super) fn beside(
        left: &Copies,
        right: &Copies,
        columns: &[(String, Type)],
        ours: usize,
        names: &[(String, String)],
    ) -> Self {
        let (of, lists, others) = parts_beside(left, right, columns, ours, names);
        let top = top_beside(left, right, ours, columns, names);
        Self {
            of,
            lists,
            others,
            top,
            ..Self::none()
        }
    }

    /// Of some tables under one another, as a `union` puts them: a column has its
    /// lists where it has them in each table that may have it, and is no copy.
    #[verus_spec(r =>
        ensures
            r.keeps_none(),
    )]
    pub(super) fn under(tables: &[Table]) -> Self {
        let (lists, others) = parts_under(tables);
        let top = top_under(tables);
        Self {
            lists,
            others,
            top,
            ..Self::none()
        }
    }

    /// Says which columns the stages from here on make rows of.
    #[verus_spec(
        ensures
            wanted is None && old(self).keeps_none() ==> final(self).keeps_none(),
    )]
    pub(super) fn want(&mut self, wanted: &Wanted) {
        self.wanted = match wanted {
            Some(of) => Some(Rc::clone(of)),
            None => None,
        };
    }

    /// Takes the columns out that are in the rows for a copy: all of them, or those
    /// that have no copy left.
    #[verus_spec(r =>
        ensures
            old(self).keeps_none() ==> r@.len() == 0 && *final(self) == *old(self),
    )]
    pub(super) fn let_go(&mut self, all: bool) -> Vec<String> {
        if self.kept.is_empty() {
            return Vec::new();
        }
        self.gone(all)
    }

    // unproved(pending #5243): no stage that is covered keeps a column for a copy
    #[verus_verify(external_body)]
    fn gone(&mut self, all: bool) -> Vec<String> {
        let (gone, kept) = std::mem::take(&mut self.kept)
            .into_iter()
            .partition(|kept| all || self.of.iter().all(|(_, source)| source != kept));
        self.kept = kept;
        for name in &gone {
            self.forget(name);
            // No column of this name is left. Beside a table that has one, as in a `union`, this
            // one says nothing of it.
            if self.lists {
                self.says(name, true);
            }
        }
        gone
    }

    /// Whether no column is in the rows for its copies alone, and no stage wants one there.
    #[verus_spec(r =>
        ensures
            r == self.keeps_none(),
    )]
    pub(super) fn is_clear(&self) -> bool {
        self.kept.is_empty() && self.wanted.is_none()
    }

    /// A column has another value now, which may have been read from a list of one.
    #[verus_spec(
        ensures
            old(self).keeps_none() ==> final(self).keeps_none(),
    )]
    pub(super) fn forget(&mut self, name: &str) {
        set_apart(
            &mut self.of,
            self.lists,
            &mut self.others,
            &mut self.top,
            name,
        );
        if !self.kept.is_empty() {
            self.keep_no_more(name);
        }
    }

    // unproved(pending #5243): no stage that is covered keeps a column for a copy
    #[verus_verify(external_body)]
    fn keep_no_more(&mut self, name: &str) {
        self.kept.retain(|kept| kept != name);
    }

    /// [`Copies::forget`] of each column that a `union` named by its type.
    // unproved(pending #5243): what `mv-expand` reads, and no stage that is covered
    #[verus_verify(external_body)]
    #[verus_spec(
        ensures
            old(self).keeps_none() ==> final(self).keeps_none(),
    )]
    pub(super) fn forget_renamed(&mut self, renamed: &[(String, String)]) {
        for (now, _) in renamed {
            self.forget(now);
        }
    }

    /// What columns set to these terms get. A hidden column is no source: the
    /// stages after it take its name for others.
    // unproved(pending #5243): what `mv-expand` reads, and no stage that is covered
    #[verus_verify(external_body)]
    pub(super) fn made(&self, set: &[(String, Term)]) -> Vec<(String, Gets)> {
        set.iter()
            .map(|(name, term)| {
                // A column set to another as the row has it has the lists itself.
                let held = under(term.draft(), "held").is_some();
                let column = field_of(term).map(|of| self.source(of));
                let gets = match column {
                    Some(source) if !held && !source.contains("::") => {
                        Gets::Copy(source.to_owned())
                    }
                    Some(source) if held && self.top.contains(source) => Gets::Top,
                    _ if keeps_its_lists(term.draft()) => Gets::List,
                    _ if is_exact(term.draft()) => Gets::Top,
                    _ => Gets::Value,
                };
                (name.clone(), gets)
            })
            .collect()
    }

    /// The same of columns renamed, which had these types. One of a type that holds no list needs
    /// no copy: it is as it came.
    // unproved(pending #5243): what `mv-expand` reads, and no stage that is covered
    #[verus_verify(external_body)]
    pub(super) fn renamed(
        &self,
        set: &[(String, Term)],
        columns: &[(String, Type)],
    ) -> Vec<(String, Gets)> {
        let mut made = self.made(set);
        for ((_, gets), (_, term)) in made.iter_mut().zip(set) {
            let ty = field_of(term).and_then(|of| columns.iter().find(|(name, _)| name == of));
            if ty.is_some_and(|(_, ty)| !ty.is_loose()) {
                *gets = Gets::List;
            }
        }
        made
    }

    /// The copies after a stage that sets columns, and leaves all the others.
    #[verus_spec(
        ensures
            old(self).keeps_none() ==> final(self).keeps_none(),
    )]
    pub(super) fn all_stay(&mut self, made: Vec<(String, Gets)>) {
        if self.kept.is_empty() {
            follow_all(
                &mut self.of,
                self.lists,
                &mut self.others,
                &mut self.top,
                made,
            );
        } else {
            self.kept_all_stay(made);
        }
    }

    // unproved(pending #5243): no stage that is covered keeps a column for a copy
    #[verus_verify(external_body)]
    fn kept_all_stay(&mut self, made: Vec<(String, Gets)>) {
        self.after(made, |_| true);
    }

    /// The copies after a stage that sets columns, and leaves of the others those named. It
    /// gives the columns that have to stay all the same, as [`Copies::after`] does.
    #[verus_spec(r =>
        ensures
            old(self).keeps_none() ==> final(self).keeps_none() && r@.len() == 0,
    )]
    pub(super) fn these_stay(&mut self, made: Vec<(String, Gets)>, stay: &[String]) -> Vec<String> {
        if self.kept.is_empty() && self.wanted.is_none() {
            follow_these(
                &mut self.of,
                self.lists,
                &mut self.others,
                &mut self.top,
                made,
                stay,
            );
            return Vec::new();
        }
        self.held_for(made, stay)
    }

    // unproved(pending #5243): no stage that is covered keeps a column for a copy
    #[verus_verify(external_body)]
    fn held_for(&mut self, made: Vec<(String, Gets)>, stay: &[String]) -> Vec<String> {
        self.after(made, |name| stay.iter().any(|s| s == name))
    }
}

#[verus_verify]
impl Copies {
    /// The same after a stage that sets columns and takes those named away.
    #[verus_spec(r =>
        ensures
            old(self).keeps_none() ==> final(self).keeps_none() && r@.len() == 0,
    )]
    pub(super) fn these_go(&mut self, made: Vec<(String, Gets)>, gone: &[String]) -> Vec<String> {
        if self.kept.is_empty() && self.wanted.is_none() {
            leave_out(
                &mut self.of,
                self.lists,
                &mut self.others,
                &mut self.top,
                made,
                gone,
            );
            return Vec::new();
        }
        self.held_of(made, gone)
    }

    // unproved(pending #5243): no stage that is covered keeps a column for a copy
    #[verus_verify(external_body)]
    fn held_of(&mut self, made: Vec<(String, Gets)>, gone: &[String]) -> Vec<String> {
        self.after(made, |name| !gone.iter().any(|one| one == name))
    }
}

impl Copies {
    /// Whether a list of one is told from its element in the column that has this
    /// one's value as it came.
    pub(super) fn has_list(&self, name: &str) -> bool {
        self.holds_list(self.source(name))
    }

    /// The same of the column and of all that is in it.
    pub(super) fn has_lists_within(&self, name: &str) -> bool {
        let source = self.source(name);
        self.holds_list(source) && !self.top.contains(source)
    }

    /// The same of the column's own value, copy or not.
    fn holds_list(&self, name: &str) -> bool {
        self.lists != self.others.contains(name)
    }

    /// Says whether a column has its lists.
    #[verus_spec(
        ensures
            old(self).keeps_none() ==> final(self).keeps_none(),
    )]
    pub(super) fn says(&mut self, name: &str, has_list: bool) {
        say(self.lists, &mut self.others, &mut self.top, name, has_list);
    }

    /// Says that a column has its own list, and may have lost those in its elements.
    #[verus_spec(
        ensures
            old(self).keeps_none() ==> final(self).keeps_none(),
    )]
    pub(super) fn says_top(&mut self, name: &str) {
        self.says(name, true);
        note_top(&mut self.top, name);
    }

    /// Says that a column has its lists: its own alone where `top` names it.
    #[verus_spec(
        ensures
            old(self).keeps_none() ==> final(self).keeps_none(),
    )]
    pub(super) fn says_listed(&mut self, name: &str, top: &[String]) {
        self.says(name, true);
        note_named(&mut self.top, name, top);
    }

    /// The column that has this one's value as it came: itself, or what it copies.
    pub(super) fn source<'a>(&'a self, name: &'a str) -> &'a str {
        let found = self.of.iter().find(|(copy, _)| copy == name);
        found.map_or(name, |(_, source)| source)
    }

    /// The copies after a stage that sets columns, and leaves of the others those
    /// that `stays` holds of. It gives the columns that have to stay all the same,
    /// for a copy whose list is made rows of later.
    pub(super) fn after(
        &mut self,
        made: Vec<(String, Gets)>,
        stays: impl Fn(&str) -> bool,
    ) -> Vec<String> {
        let set: BTreeSet<String> = made.iter().map(|(name, _)| name.clone()).collect();
        let (of, others, top) = (&mut self.of, &mut self.others, &mut self.top);
        let none = BTreeSet::new();
        let wanted = self.wanted.as_deref().unwrap_or(&none);
        let held = follow(of, self.lists, others, top, wanted, made, &stays);
        self.kept.retain(|kept| !set.contains(kept) && stays(kept));
        self.kept.extend(held.iter().cloned());
        held
    }
}

/// The copies, the flag and the other columns of [`Copies::beside`].
// unproved(pending #5243): what `mv-expand` reads, and no stage that is covered
#[verus_verify(external_body)]
fn parts_beside(
    left: &Copies,
    right: &Copies,
    columns: &[(String, Type)],
    ours: usize,
    names: &[(String, String)],
) -> (Vec<(String, String)>, bool, BTreeSet<String>) {
    let now = |was: &str| {
        let found = names.iter().find(|(old, _)| old == was);
        found.map_or(was, |(_, new)| new).to_owned()
    };
    let was = |now: &str| {
        let found = names.iter().find(|(_, new)| new == now);
        found.map_or(now, |(old, _)| old).to_owned()
    };
    let (mine, theirs) = columns.split_at(ours);
    let lists = left.lists && right.lists;
    let mut others = BTreeSet::new();
    let mut unused = BTreeSet::new();
    // A column that no side is known to have has no list where either says so of it.
    if lists {
        others.extend(left.others.iter().cloned());
        others.extend(right.others.iter().map(|name| now(name)));
    }
    for (name, _) in mine {
        say(lists, &mut others, &mut unused, name, left.holds_list(name));
    }
    for (name, _) in theirs {
        say(
            lists,
            &mut others,
            &mut unused,
            name,
            right.holds_list(&was(name)),
        );
    }
    // A copy of the right's stays one where it and its source are both columns of
    // its own after the `join`.
    let stays = |name: &String| theirs.iter().any(|(one, _)| one == name);
    let mut of = left.of.clone();
    of.extend(
        right
            .of
            .iter()
            .map(|(copy, source)| (now(copy), now(source)))
            .filter(|(copy, source)| stays(copy) && stays(source)),
    );
    (of, lists, others)
}

/// The flag and the other columns of [`Copies::under`].
// unproved(pending #5243): what `mv-expand` reads, and no stage that is covered
#[verus_verify(external_body)]
fn parts_under(tables: &[Table]) -> (bool, BTreeSet<String>) {
    let mut open = tables.iter().filter(|table| table.open).peekable();
    let lists = open.peek().is_some() && open.all(|table| table.copies.lists);
    let mut names = BTreeSet::new();
    for table in tables {
        names.extend(table.columns.iter().map(|(name, _)| name));
        names.extend(&table.copies.others);
    }
    let mut others = BTreeSet::new();
    let mut unused = BTreeSet::new();
    for name in names {
        let mut may = tables
            .iter()
            .filter(|table| table.open || table.columns.iter().any(|(one, _)| one == name))
            .peekable();
        let has = may.peek().is_some() && may.all(|table| table.copies.holds_list(name));
        say(lists, &mut others, &mut unused, name, has);
    }
    (lists, others)
}

/// The columns of [`Copies::beside`] that have their own list alone.
// unproved(pending #5243): which columns have their own list alone; nothing is claimed of it
#[verus_verify(external_body)]
fn top_beside(
    left: &Copies,
    right: &Copies,
    ours: usize,
    columns: &[(String, Type)],
    names: &[(String, String)],
) -> BTreeSet<String> {
    let (_, theirs) = columns.split_at(ours);
    let mut top = left.top.clone();
    for (name, _) in theirs {
        let was = names.iter().find(|(_, new)| new == name);
        if right.top.contains(was.map_or(name, |(old, _)| old)) {
            top.insert(name.clone());
        }
    }
    top
}

/// The columns of [`Copies::under`] that have their own list alone: in any of the tables.
// unproved(pending #5243): which columns have their own list alone; nothing is claimed of it
#[verus_verify(external_body)]
fn top_under(tables: &[Table]) -> BTreeSet<String> {
    let all = tables.iter().flat_map(|table| table.copies.top.iter());
    all.cloned().collect()
}

// unproved(pending #5243): which columns have their own list alone; nothing is claimed of it
#[verus_verify(external_body)]
fn note_top(top: &mut BTreeSet<String>, name: &str) {
    top.insert(name.to_owned());
}

// unproved(pending #5243): which columns have their own list alone; nothing is claimed of it
#[verus_verify(external_body)]
fn note_named(top: &mut BTreeSet<String>, name: &str, of: &[String]) {
    if of.iter().any(|one| one == name) {
        note_top(top, name);
    }
}

/// Says whether a column has its lists, where the others have them or not.
// unproved(pending #5243): what `mv-expand` reads, and no stage that is covered
#[verus_verify(external_body)]
fn say(
    lists: bool,
    others: &mut BTreeSet<String>,
    top: &mut BTreeSet<String>,
    name: &str,
    has_list: bool,
) {
    top.remove(name);
    if lists == has_list {
        others.remove(name);
    } else {
        others.insert(name.to_owned());
    }
}

/// A column is no copy and has none, and has no list.
// unproved(pending #5243): what `mv-expand` reads, and no stage that is covered
#[verus_verify(external_body)]
fn set_apart(
    of: &mut Vec<(String, String)>,
    lists: bool,
    others: &mut BTreeSet<String>,
    top: &mut BTreeSet<String>,
    name: &str,
) {
    say(lists, others, top, name, false);
    of.retain(|(copy, source)| copy != name && source != name);
}

/// [`follow`], where every other column stays.
// unproved(pending #5243): what `mv-expand` reads, and no stage that is covered
#[verus_verify(external_body)]
fn follow_all(
    of: &mut Vec<(String, String)>,
    lists: bool,
    others: &mut BTreeSet<String>,
    top: &mut BTreeSet<String>,
    made: Vec<(String, Gets)>,
) {
    follow(of, lists, others, top, &BTreeSet::new(), made, &|_| true);
}

/// [`follow`], where these other columns stay and no copy is wanted.
// unproved(pending #5243): what `mv-expand` reads, and no stage that is covered
#[verus_verify(external_body)]
fn follow_these(
    of: &mut Vec<(String, String)>,
    lists: bool,
    others: &mut BTreeSet<String>,
    top: &mut BTreeSet<String>,
    made: Vec<(String, Gets)>,
    stay: &[String],
) {
    let stays = |name: &str| stay.iter().any(|s| s == name);
    follow(of, lists, others, top, &BTreeSet::new(), made, &stays);
}

/// [`follow`], where these columns go and no copy is wanted.
// unproved(pending #5243): what `mv-expand` reads, and no stage that is covered
#[verus_verify(external_body)]
fn leave_out(
    of: &mut Vec<(String, String)>,
    lists: bool,
    others: &mut BTreeSet<String>,
    top: &mut BTreeSet<String>,
    made: Vec<(String, Gets)>,
    gone: &[String],
) {
    let stays = |name: &str| !gone.iter().any(|one| one == name);
    follow(of, lists, others, top, &BTreeSet::new(), made, &stays);
}

/// The copies after a stage that makes columns, and leaves of the others those that `stays`
/// holds of. It gives the sources that do not stay, of copies that are wanted.
fn follow(
    of: &mut Vec<(String, String)>,
    lists: bool,
    others: &mut BTreeSet<String>,
    top: &mut BTreeSet<String>,
    wanted: &BTreeSet<String>,
    made: Vec<(String, Gets)>,
    stays: &impl Fn(&str) -> bool,
) -> Vec<String> {
    let set: BTreeSet<String> = made.iter().map(|(name, _)| name.clone()).collect();
    of.retain(|(copy, _)| !set.contains(copy) && stays(copy));
    for (name, gets) in made {
        say(
            lists,
            others,
            top,
            &name,
            matches!(gets, Gets::List | Gets::Top),
        );
        if matches!(gets, Gets::Top) {
            note_top(top, &name);
        }
        if let Gets::Copy(source) = gets {
            of.push((name, source));
        }
    }
    let mut held: Vec<String> = Vec::new();
    of.retain(|(copy, source)| {
        if set.contains(source) {
            return false;
        }
        if stays(source) {
            return true;
        }
        if !wanted.contains(copy) {
            return false;
        }
        if !held.contains(source) {
            held.push(source.clone());
        }
        true
    });
    held
}

/// The columns whose lists some stage makes rows of, by each name that they have on
/// the way there; `None` where no stage makes rows of a list.
#[verus_spec(r =>
    ensures
        r is Some ==> expands(stages@),
)]
pub(super) fn wanted(stages: &[Stage]) -> Wanted {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= stages@.len(),
        decreases stages@.len() - i,
    ))]
    while i < stages.len() {
        if matches!(
            stages[i].is,
            Does::Expand(Expand { copied: true, .. })
                | Does::Apply(Expand { copied: true, .. }, ..)
                | Does::Listed(_)
        ) {
            proof! { lemma_expands(stages@, i as int); }
            return Some(Rc::new(wanted_by(stages)));
        }
        i += 1;
    }
    None
}

// unproved(pending #5243): what `mv-expand` reads, and no stage that is covered
#[verus_verify(external_body)]
fn wanted_by(stages: &[Stage]) -> BTreeSet<String> {
    let mut found = BTreeSet::new();
    want_back(stages, &mut found);
    found
}

/// What some stages need, from the last to the first, by each name that it has on
/// the way: a column whose value goes into a wanted one is wanted.
// unproved(pending #5243): what `mv-expand` reads, and no stage that is covered
#[verus_verify(external_body)]
fn want_back(stages: &[Stage], found: &mut BTreeSet<String>) {
    for stage in stages.iter().rev() {
        match &stage.is {
            Does::Expand(of) => want_lists(of, found),
            Does::Apply(of, inner, _) => {
                want_back(inner, found);
                want_lists(of, found);
            }
            Does::Listed(names) => found.extend(names.iter().cloned()),
            Does::Rename(pairs) => {
                for (new, old) in pairs {
                    if found.contains(new) {
                        found.insert(old.clone());
                    }
                }
            }
            Does::Extend(items) | Does::Project(items) | Does::Distinct(_, items) => {
                want_values(items, found);
            }
            Does::Summarize(aggs, keys) => {
                want_values(aggs, found);
                want_values(keys, found);
            }
            // `l1` of a `join` is the right's `l`.
            Does::Join(_) => {
                let before: Vec<String> = found
                    .iter()
                    .filter_map(|name| of_right(name).map(str::to_owned))
                    .collect();
                found.extend(before);
            }
            _ => {}
        }
    }
}

/// The name before a `join` of a column that it numbered.
// unproved(pending #5243): what `mv-expand` reads, and no stage that is covered
fn of_right(name: &str) -> Option<&str> {
    let base = name.trim_end_matches(|c: char| c.is_ascii_digit());
    (base.len() < name.len() && !base.is_empty()).then_some(base)
}

/// Every list of a `mv-expand` or `mv-apply` is wanted: the column it is, and what
/// its value mentions.
// unproved(pending #5243): what `mv-expand` reads, and no stage that is covered
#[verus_verify(external_body)]
fn want_lists(of: &Expand, found: &mut BTreeSet<String>) {
    for (item, _) in &of.lists {
        if let Some(name) = copied(item) {
            found.insert(name.to_owned());
        }
        if let Some(value) = value_of(item) {
            mentioned(value, found);
        }
    }
}

/// What the values of wanted columns mention is wanted. An item without a name may
/// give several columns, by the names of what it mentions.
// unproved(pending #5243): what `mv-expand` reads, and no stage that is covered
#[verus_verify(external_body)]
fn want_values(items: &[Item], found: &mut BTreeSet<String>) {
    for item in items {
        let Some(value) = value_of(item) else {
            continue;
        };
        // `arg_max(t, x=d)` gives `d` under the name `x`.
        for (name, of) in named_arguments(value) {
            if found.contains(name) {
                mentioned(of, found);
            }
        }
        let mut read = BTreeSet::new();
        mentioned(value, &mut read);
        let wanted = match &item.gives {
            Gives::Named(name, _) => found.contains(name),
            _ => read.iter().any(|name| found.contains(name)),
        };
        if wanted {
            found.append(&mut read);
        }
    }
}

/// The names that an item gives its columns, but for one that is the name of a column it reads.
// unproved(pending #5243): which columns a later stage keeps the lists of; nothing is claimed of it
#[verus_verify(external_body)]
fn names_given(item: &Item, value: &Expr) -> BTreeSet<String> {
    let mut names: BTreeSet<String> = named_arguments(value)
        .map(|(name, _)| name.clone())
        .collect();
    match (&item.gives, &value.says) {
        (Gives::Named(name, _), _) => drop(names.insert(name.clone())),
        (Gives::Several(each, _), _) => names.extend(each.iter().cloned()),
        (Gives::Unnamed(_), Says::Call(call)) => {
            let first = match call.args.first() {
                Some(Argument::Of(of)) => match &of.says {
                    Says::Name(name) => Some(name.text.clone()),
                    _ => None,
                },
                _ => None,
            };
            names.extend(first.and_then(|first| aggregate_title(&call.name, Some(first))));
        }
        (Gives::Unnamed(_), _) => {}
    }
    names
}

/// The arguments of a call that the query names, with the names.
// unproved(pending #5243): what `mv-expand` reads, and no stage that is covered
fn named_arguments(of: &Expr) -> impl Iterator<Item = (&String, &Expr)> {
    let args: &[Argument] = match &of.says {
        Says::Call(call) => &call.args,
        _ => &[],
    };
    args.iter().filter_map(|one| match one {
        Argument::Named(name, Some(of), _) => Some((name, of)),
        _ => None,
    })
}

/// The names that a value reads.
// unproved(pending #5243): what `mv-expand` reads, and no stage that is covered
#[verus_verify(external_body)]
fn mentioned(of: &Expr, found: &mut BTreeSet<String>) {
    match &of.says {
        Says::Name(name) => {
            found.insert(name.text.clone());
        }
        Says::Side(_, name) => {
            found.insert(name.clone());
        }
        _ => each_part(of, &mut |part| mentioned(part, found)),
    }
}

/// The values that stand in a value.
// unproved(pending #5243): a walk of the tree; Verus reads no `dyn FnMut`
fn each_part(of: &Expr, then: &mut dyn FnMut(&Expr)) {
    match &of.says {
        Says::All(each) | Says::Any(each) => each.iter().for_each(then),
        Says::Compare(_, a, b) | Says::Index(a, b) => {
            then(a);
            then(b);
        }
        Says::Between(_, a, b, c) => {
            then(a);
            then(b);
            then(c);
        }
        Says::Chain(first, rest) => {
            then(first);
            for (_, of) in rest {
                then(of);
            }
        }
        Says::Among(_, a, set) => {
            then(a);
            if let Set::Listed(each) = set {
                each.iter().for_each(then);
            }
        }
        Says::Minus(a) | Says::Plus(a) | Says::Member(a, _) => then(a),
        Says::Not(call) | Says::Call(call) => {
            for one in &call.args {
                match one {
                    Argument::Of(of) | Argument::Named(_, Some(of), _) => then(of),
                    _ => {}
                }
            }
        }
        _ => {}
    }
}

/// The columns whose own list a value asks for.
#[verus_verify]
#[derive(Default)]
struct Asked {
    /// By what a function of lists is given, and what an index is of.
    lists: BTreeSet<String>,
    /// By what compares a value, asks whether it is there, or makes it a text or a number.
    values: BTreeSet<String>,
}

/// Adds the columns whose own list a value asks for.
// unproved(pending #5243): which columns a later stage keeps the lists of; nothing is claimed of it
#[verus_verify(external_body)]
fn asked(of: &Expr, found: &mut Asked) {
    match &of.says {
        Says::Index(a, _) => given(a, &mut found.lists),
        Says::Compare(written, ..) | Says::Among(written, ..) if searches(written) => {}
        Says::Compare(..) | Says::Between(..) | Says::Chain(..) | Says::Minus(_) => {
            each_part(of, &mut |part| given(part, &mut found.values));
        }
        Says::Among(_, a, _) => given(a, &mut found.values),
        Says::Not(call) | Says::Call(call) => {
            for (i, one) in call.args.iter().enumerate() {
                let Argument::Of(of) = one else {
                    continue;
                };
                if asks_lists(&call.name, i) {
                    given(of, &mut found.lists);
                } else if asks_values(&call.name) {
                    given(of, &mut found.values);
                }
            }
        }
        _ => {}
    }
    each_part(of, &mut |part| asked(part, found));
}

/// The columns that a value may be, or hold: not one of which it is a member, for a bag keeps
/// the lists in it.
// unproved(pending #5243): which columns a later stage keeps the lists of; nothing is claimed of it
#[verus_verify(external_body)]
fn given(of: &Expr, found: &mut BTreeSet<String>) {
    match &of.says {
        Says::Name(name) => {
            found.insert(name.text.clone());
        }
        Says::Member(..) => {}
        _ => each_part(of, &mut |part| given(part, found)),
    }
}

/// Whether a function reads the argument with this number as a list, and no other way.
// unproved(pending #5243): which columns a later stage keeps the lists of; nothing is claimed of it
#[verus_verify(external_body)]
fn asks_lists(name: &str, i: usize) -> bool {
    matches!(name, "array_concat" | "set_union")
        || (looks(name, i) && !writes_text(name))
        || (name, i) == ("array_slice", 0)
}

/// Whether a function may tell a list of one from its element in what it is given, as one that
/// converts the value or writes it as a text does: each that is no aggregate and no search.
// unproved(pending #5243): which columns a later stage keeps the lists of; nothing is claimed of it
#[verus_verify(external_body)]
fn asks_values(name: &str) -> bool {
    // An aggregate of a column counts, orders or gathers its values as they are.
    let gathers = aggregate_title(name, Some(String::from("x"))).is_some();
    !gathers && !searches(name)
}

/// The columns that have lost a list of one on the way, as a pipeline goes.
#[derive(Default, Clone)]
pub(super) struct Lost {
    /// By name.
    names: BTreeSet<String>,
    /// Of these, the columns that lost it by another stage than one that makes rows of elements:
    /// an element that is itself a list of one is rare, and to keep it takes two more stages.
    told: BTreeSet<String>,
    /// Whether every column may have: after `arg_max(x, *)`.
    all: bool,
    /// Whether these are the rows that a `mv-apply` makes, where a column that is set to one of
    /// the rows around them may have too.
    within: bool,
    /// The columns that are known to be `dynamic`. Only these are kept for what compares or
    /// converts them: a column of another type holds no list, and one whose type nobody knows is
    /// read as a value there.
    dynamic: BTreeSet<String>,
    /// Whether any column may be, for the rows are those of a parameter or of a function.
    any: bool,
}

impl Lost {
    fn has(&self, name: &str) -> bool {
        self.all || self.names.contains(name)
    }

    /// Of the columns that a stage asks for the lists of, those that have lost one.
    // unproved(pending #5243): which columns a later stage keeps the lists of; nothing is claimed
    // of it
    fn of_asked(&self, asked: Asked) -> BTreeSet<String> {
        let Asked { mut lists, values } = asked;
        lists.retain(|name| self.has(name));
        if !self.within {
            let told = |name: &String| self.all || self.told.contains(name);
            let may = |name: &String| self.any || self.dynamic.contains(name);
            lists.extend(values.into_iter().filter(|name| told(name) && may(name)));
        }
        lists
    }

    /// The columns that are kept for a function that the rows are given to: it may ask for any.
    // unproved(pending #5243): which columns a later stage keeps the lists of; nothing is claimed
    // of it
    fn for_function(&self) -> BTreeSet<String> {
        let told = |name: &&String| self.all || self.told.contains(*name);
        let mut names: BTreeSet<String> = self.dynamic.iter().filter(told).cloned().collect();
        if self.any {
            names.extend(self.told.iter().cloned());
        }
        names
    }

    /// Notes that a column has lost a list, `told` by another stage than one of elements.
    // unproved(pending #5243): which columns a later stage keeps the lists of; nothing is claimed
    // of it
    fn lose(&mut self, name: &str, told: bool) {
        self.names.insert(name.to_owned());
        if told {
            self.told.insert(name.to_owned());
        }
    }

    /// After a stage. A name that the stage gives another value stays: that only keeps a list
    /// that nobody has lost.
    // unproved(pending #5243): which columns a later stage keeps the lists of; nothing is claimed
    // of it
    fn after(&mut self, stage: &Does, lets: &mut LostLets<'_>) {
        match stage {
            Does::Rename(pairs) => {
                for (new, old) in pairs {
                    self.lose(new, true);
                    if self.dynamic.contains(old) {
                        self.dynamic.insert(new.clone());
                    }
                }
            }
            Does::Expand(of) => self.elements(of),
            Does::Apply(of, inner, _) => {
                self.elements(of);
                let within = std::mem::replace(&mut self.within, true);
                let (dynamic, any) = (self.dynamic.clone(), self.any);
                for stage in inner {
                    self.after(&stage.is, lets);
                }
                self.within = within;
                // The columns of the row around it stay.
                self.dynamic.extend(dynamic);
                self.any |= any;
            }
            Does::Extend(items) | Does::Distinct(true, items) => self.items(items, false, lets),
            Does::Project(items) | Does::Distinct(false, items) => {
                let (dynamic, any) = self.only(items.iter(), lets);
                self.items(items, false, lets);
                (self.dynamic, self.any) = (dynamic, any);
            }
            Does::Summarize(aggs, keys) => {
                let (dynamic, any) = self.only(aggs.iter().chain(keys), lets);
                self.items(aggs, true, lets);
                self.items(keys, true, lets);
                (self.dynamic, self.any) = (dynamic, any);
            }
            Does::Join(join) => {
                if let Some(right) = &join.right {
                    self.joined(Self::of_source(right, lets), true);
                }
            }
            Does::Union(union) => self.union(union, lets),
            Does::Invoke(call) => {
                let made = Self::of_call(call, lets);
                // Its rows have the columns that the function gives.
                self.dynamic.clear();
                self.any = false;
                self.joined(made, false);
            }
            Does::Unread(..) => self.any = true,
            _ => {}
        }
    }

    /// What the tables of a `union` lost.
    // unproved(pending #5243): which columns a later stage keeps the lists of; nothing is claimed
    // of it
    fn union(&mut self, union: &Union, lets: &mut LostLets<'_>) {
        for leg in &union.legs {
            self.joined(Self::of_source(&leg.of, lets), false);
        }
    }

    /// What another table lost that gives its columns here. The ones of a `join` may stand under a
    /// number: `d1` is the right's `d`.
    // unproved(pending #5243): which columns a later stage keeps the lists of; nothing is claimed
    // of it
    fn joined(&mut self, other: Self, numbered: bool) {
        self.all |= other.all;
        self.any |= other.any;
        for (theirs, ours) in [
            (other.names, &mut self.names),
            (other.told, &mut self.told),
            (other.dynamic, &mut self.dynamic),
        ] {
            for name in theirs {
                if numbered {
                    let base = of_right(&name).unwrap_or(&name);
                    ours.extend((1..10).map(|i| format!("{base}{i}")));
                }
                ours.insert(name);
            }
        }
    }

    /// The elements that a stage makes rows of.
    // unproved(pending #5243): which columns a later stage keeps the lists of; nothing is claimed
    // of it
    fn elements(&mut self, of: &Expand) {
        for name in element_names(of) {
            self.names.insert(name.to_owned());
            self.dynamic.insert(name.to_owned());
        }
    }

    /// Whether a value may be `dynamic`, as far as its columns and its function say.
    // unproved(pending #5243): which columns a later stage keeps the lists of; nothing is claimed
    // of it
    fn is_dynamic(&self, of: &Expr, lets: &LostLets<'_>) -> bool {
        match &of.says {
            Says::Name(name) => match name.stands {
                Stands::Nothing => self.any || self.dynamic.contains(&name.text),
                Stands::Let(_) | Stands::Given(_) => true,
            },
            Says::Call(call) if !matches!(call.stands, Stands::Nothing) => true,
            Says::Call(call) if passes_on(&call.name) => call.args.iter().any(|one| match one {
                Argument::Of(of) | Argument::Named(_, Some(of), _) => self.is_dynamic(of, lets),
                _ => false,
            }),
            Says::Call(call) => {
                !gives_plain(&call.name) && !lets.gives_plain(&call.name, call.args.len())
            }
            Says::Side(..)
            | Says::Member(..)
            | Says::Index(..)
            | Says::Dynamic(_)
            | Says::Scalar(_)
            | Says::Star
            | Says::Unread(_) => true,
            Says::All(_)
            | Says::Any(_)
            | Says::Not(_)
            | Says::Compare(..)
            | Says::Among(..)
            | Says::Between(..)
            | Says::Chain(..)
            | Says::Minus(_)
            | Says::Plus(_)
            | Says::Literal(_) => false,
        }
    }

    /// Of the columns that these items give, and no others, those that may be `dynamic`, and
    /// whether any may be.
    // unproved(pending #5243): which columns a later stage keeps the lists of; nothing is claimed
    // of it
    fn only<'i>(
        &self,
        items: impl Iterator<Item = &'i Item>,
        lets: &LostLets<'_>,
    ) -> (BTreeSet<String>, bool) {
        let (mut dynamic, mut any) = (BTreeSet::new(), false);
        for item in items {
            let Some(value) = value_of(item) else {
                continue;
            };
            let star = match &value.says {
                Says::Star => true,
                Says::Call(call) => call.args.iter().any(Argument::is_star),
                _ => false,
            };
            if star {
                dynamic.extend(self.dynamic.iter().cloned());
                any |= self.any;
            }
            if self.is_dynamic(value, lets) {
                let mut names = names_given(item, value);
                mentioned(value, &mut names);
                dynamic.append(&mut names);
            }
        }
        (dynamic, any)
    }

    /// The columns of some items: each that loses a list, and each of a value that has.
    // unproved(pending #5243): which columns a later stage keeps the lists of; nothing is claimed
    // of it
    fn items(&mut self, items: &[Item], lose: bool, lets: &LostLets<'_>) {
        for item in items {
            let Some(value) = value_of(item) else {
                continue;
            };
            let given = names_given(item, value);
            if self.is_dynamic(value, lets) {
                self.dynamic.extend(given.iter().cloned());
            }
            let mut read = BTreeSet::new();
            mentioned(value, &mut read);
            if let Says::Call(call) = &value.says {
                self.all |= lose && call.args.iter().any(Argument::is_star);
            }
            let told = lose || read.iter().any(|name| self.all || self.told.contains(name));
            let lose = lose || (self.within && !read.is_empty());
            if !lose && !read.iter().any(|name| self.has(name)) {
                continue;
            }
            for name in &given {
                self.lose(name, told);
            }
            if matches!(item.gives, Gives::Named(..)) {
                continue;
            }
            for name in &read {
                self.lose(name, told);
            }
        }
    }

    /// Of the rows of a source: what the stages lose of the table that it is.
    // unproved(pending #5243): which columns a later stage keeps the lists of; nothing is claimed
    // of it
    fn of_source(source: &Source, lets: &mut LostLets<'_>) -> Self {
        match &source.is {
            Primary::Of(of) | Primary::Once(of) => Self::of_table(of, lets),
            Primary::Union(union) => {
                let mut lost = Self::default();
                lost.union(union, lets);
                lost
            }
            Primary::Named(Name {
                stands: Stands::Let(one),
                ..
            }) => {
                if let Some(lost) = lets.found.get(&one.at.start) {
                    return lost.clone();
                }
                let Of::Table(of) = &one.of else {
                    return Self::of_any();
                };
                let lost = Self::of_table(of, lets);
                lets.found.insert(one.at.start, lost.clone());
                lost
            }
            Primary::Named(Name {
                text,
                stands: Stands::Nothing,
                ..
            })
            | Primary::Elsewhere(_, text) => Self {
                dynamic: lets.dynamic_of(text),
                ..Self::default()
            },
            Primary::Written(columns, _) | Primary::External(columns, _) => {
                let lists = columns.iter().filter(|(_, ty)| matches!(ty, Type::Dyn));
                Self {
                    dynamic: lists.map(|(name, _)| name.clone()).collect(),
                    ..Self::default()
                }
            }
            Primary::Print(items) => {
                let mut lost = Self::default();
                lost.items(items, false, lets);
                lost
            }
            Primary::Points(..) | Primary::Search(_) => Self::default(),
            Primary::Call(of) => Self::of_called(of, lets),
            Primary::Value(of) => Self::of_called(of, lets),
            _ => Self::of_any(),
        }
    }

    // unproved(pending #5243): which columns a later stage keeps the lists of; nothing is claimed
    // of it
    fn of_called(of: &Expr, lets: &mut LostLets<'_>) -> Self {
        match of.call() {
            Some(call) => Self::of_call(call, lets),
            None => Self::of_any(),
        }
    }

    // unproved(pending #5243): which columns a later stage keeps the lists of; nothing is claimed
    // of it
    fn of_call(call: &Call, lets: &mut LostLets<'_>) -> Self {
        let (at, of) = match call.stands.function() {
            Some((
                one,
                Function {
                    body: Body::Table(of),
                    ..
                },
            )) => (one.at.start, of),
            _ => return Self::of_any(),
        };
        if let Some(lost) = lets.found.get(&at) {
            return lost.clone();
        }
        let lost = Self::of_table(of, lets);
        lets.found.insert(at, lost.clone());
        lost
    }

    // unproved(pending #5243): which columns a later stage keeps the lists of; nothing is claimed
    // of it
    fn of_any() -> Self {
        Self {
            any: true,
            ..Self::default()
        }
    }

    // unproved(pending #5243): which columns a later stage keeps the lists of; nothing is claimed
    // of it
    fn of_table(of: &Tabular, lets: &mut LostLets<'_>) -> Self {
        let mut lost = Self::of_source(&of.source, lets);
        for stage in &of.stages {
            lost.after(&stage.is, lets);
        }
        lost
    }
}

/// What each `let` that was read so far loses, by where the query writes it.
#[derive(Default)]
pub(super) struct LostLets<'q> {
    found: BTreeMap<usize, Lost>,
    /// What knows the columns of the workspace's tables, and what knows the functions.
    known: Option<(&'q Catalog, &'q Profile)>,
}

impl<'q> LostLets<'q> {
    pub(super) fn new(catalog: &'q Catalog, profile: &'q Profile) -> Self {
        Self {
            found: BTreeMap::new(),
            known: Some((catalog, profile)),
        }
    }

    /// Whether the profile says of a function that it gives a value of another type.
    // unproved(pending #5243): which columns a later stage keeps the lists of; nothing is claimed
    // of it
    fn gives_plain(&self, function: &str, count: usize) -> bool {
        let row = self
            .known
            .and_then(|(_, profile)| row_of(profile, "function", function, count));
        let gives = row.and_then(|row| row.gives.as_deref());
        gives.is_some_and(|gives| !matches!(gives, "dynamic" | "all" | "first" | "last"))
    }

    /// The columns of a table of the workspace that the catalogue says are `dynamic`.
    // unproved(pending #5243): which columns a later stage keeps the lists of; nothing is claimed
    // of it
    fn dynamic_of(&self, table: &str) -> BTreeSet<String> {
        let Some((catalog, _)) = self.known else {
            return BTreeSet::new();
        };
        // Of these nobody knows all the columns, and no type is taken for known.
        if catalog.asim_parser(table).is_some() || table.contains('*') || table.ends_with("_CL") {
            return BTreeSet::new();
        }
        let columns = catalog.columns_for_table(table).into_iter();
        let lists = columns.filter(|one| {
            let ty = one.type_name.as_deref().map(Type::named);
            matches!(ty, Some(Type::Dyn))
        });
        lists.map(|one| one.name.to_string()).collect()
    }
}

/// Whether a function or an aggregate gives one of its arguments, or a value of a column, as it is.
// unproved(pending #5243): which columns a later stage keeps the lists of; nothing is claimed of it
#[verus_verify(external_body)]
fn passes_on(name: &str) -> bool {
    matches!(
        name,
        "take_any"
            | "take_anyif"
            | "any"
            | "anyif"
            | "arg_max"
            | "arg_min"
            | "max"
            | "maxif"
            | "min"
            | "minif"
            | "coalesce"
            | "iff"
            | "iif"
            | "case"
            | "prev"
            | "next"
            | "materialize"
    )
}

/// Whether a function or an aggregate never gives a `dynamic`, as far as its name says. The others
/// may.
// unproved(pending #5243): which columns a later stage keeps the lists of; nothing is claimed of it
#[verus_verify(external_body)]
fn gives_plain(name: &str) -> bool {
    let converts = name.starts_with("to") && !matches!(name, "todynamic" | "toobject" | "toscalar");
    let starts = [
        "avg",
        "count",
        "dcount",
        "sum",
        "stdev",
        "variance",
        "str",
        "is",
        "not",
        "replace",
        "trim",
        "format_",
        "datetime_",
        "startof",
        "endof",
        "dayof",
        "hash",
        "ipv4_is_",
        "base64_encode",
        "base64_decode_tostring",
        "url_",
    ];
    converts
        || starts.iter().any(|start| name.starts_with(start))
        || matches!(
            name,
            "now"
                | "ago"
                | "bin"
                | "floor"
                | "ceiling"
                | "round"
                | "abs"
                | "substring"
                | "extract"
                | "indexof"
                | "array_length"
                | "array_index_of"
                | "set_has_element"
                | "gettype"
                | "percentile"
                | "hourofday"
                | "row_number"
                | "row_cumsum"
                | "make_datetime"
                | "make_timespan"
        )
}

/// Puts [`Does::Listed`] before each stage that asks for the list of a column which an earlier
/// stage would leave as its element: `project-rename`, an aggregate, a key or `mv-expand`. Those
/// stages then set the column as it stands.
// unproved(pending #5243): which columns a later stage keeps the lists of; nothing is claimed of it
pub(super) fn keep_asked(source: &Source, stages: &mut Vec<Stage>, lets: &mut LostLets<'_>) {
    keep_after(Lost::of_source(source, lets), stages, lets);
}

/// [`keep_asked`] of stages over rows that have lost these. It says whether there is such a stage.
// unproved(pending #5243): which columns a later stage keeps the lists of; nothing is claimed of it
fn keep_after(mut lost: Lost, stages: &mut Vec<Stage>, lets: &mut LostLets<'_>) -> bool {
    let mut found = false;
    let mut out = Vec::with_capacity(stages.len());
    for mut stage in stages.drain(..) {
        let mut reads = Asked::default();
        // What the pipeline of a `mv-apply` needs of the row around it.
        let mut around = BTreeSet::new();
        // The pipeline of a `mv-apply` reads the elements, and the columns before it.
        if let Does::Apply(of, inner, _) = &mut stage.is {
            let mut within = lost.clone();
            let elements: Vec<String> = element_names(of).into_iter().map(str::to_owned).collect();
            within.names.extend(elements.iter().cloned());
            within.within = true;
            if keep_after(within, inner, lets) {
                want_back(inner, &mut around);
                around.retain(|name| !elements.contains(name));
            }
        }
        match &stage.is {
            Does::Where(Some(of)) => asked(of, &mut reads),
            Does::Extend(items) | Does::Project(items) | Does::Distinct(_, items) => {
                items
                    .iter()
                    .filter_map(value_of)
                    .for_each(|of| asked(of, &mut reads));
            }
            Does::Summarize(aggs, keys) => {
                let all = aggs.iter().chain(keys).filter_map(value_of);
                all.for_each(|of| asked(of, &mut reads));
            }
            _ => {}
        }
        let mut names = lost.of_asked(reads);
        names.append(&mut around);
        if matches!(stage.is, Does::Invoke(_)) {
            names.append(&mut lost.for_function());
        }
        if !names.is_empty() {
            found = true;
            let at = ByteSpan::new(stage.at.start, stage.at.start);
            let is = Does::Listed(names.into_iter().collect());
            out.push(Stage { at, is });
        }
        lost.after(&stage.is, lets);
        out.push(stage);
    }
    *stages = out;
    found
}

/// The column an item may be a copy of: `d`, or `todynamic(d)`.
fn copied(of: &Item) -> Option<&str> {
    let (Gives::Named(_, Some(of)) | Gives::Unnamed(of)) = &of.gives else {
        return None;
    };
    named(of)
}

fn named(mut of: &Expr) -> Option<&str> {
    loop {
        match &of.says {
            Says::Name(name) => return Some(&name.text),
            Says::Call(call) => match call.args.as_slice() {
                [Argument::Of(inner)] => of = inner,
                _ => return None,
            },
            _ => return None,
        }
    }
}

/// Says of each `mv-expand` and `mv-apply` of a pipeline whether a list of it may be a copy of
/// another column.
/// Where none may, it reads the column itself, and no stage before it keeps one for it.
// unproved(pending #5243): what `mv-expand` reads, and no stage that is covered
pub(super) fn mark_copied(source: &mut Source, stages: &mut [Stage]) {
    let after = mark(&|name| may_copy(source, &[], name), stages, BTreeSet::new());
    if !after.is_empty() {
        carry(source, &after);
    }
}

/// [`mark_copied`] of stages over a table of which `outer` says whether a column may be a
/// copy, and whose reader makes rows of the columns `after`. It gives the columns of that table that
/// are made rows of.
// unproved(pending #5243): what `mv-expand` reads, and no stage that is covered; Verus reads no
// `dyn Fn`
fn mark(
    outer: &dyn Fn(&str) -> bool,
    stages: &mut [Stage],
    mut after: BTreeSet<String>,
) -> BTreeSet<String> {
    for i in (0..stages.len()).rev() {
        let (before, rest) = stages.split_at_mut(i);
        let Some(stage) = rest.first_mut() else {
            continue;
        };
        // The tables that a `join` or a `union` brings make elements for them.
        if matches!(stage.is, Does::Join(_) | Does::Union(_)) {
            carry_into(&mut stage.is, &after);
        }
        let mut later = BTreeSet::new();
        if matches!(stage.is, Does::Expand(_) | Does::Apply(..)) {
            later.clone_from(&after);
        }
        let may =
            |name: &str| before.iter().any(|stage| gives_copy(&stage.is, name)) || outer(name);
        // What the pipeline of a `mv-apply` makes of an element is read later too, and there
        // the element is what a list may be.
        if let Does::Apply(of, inner, _) = &mut stage.is {
            tell(inner, &after);
            mark(
                &|name| gives_element(of, name) || may(name),
                inner,
                after.clone(),
            );
            want_back(inner, &mut later);
        }
        if let Does::Expand(of) | Does::Apply(of, ..) = &mut stage.is {
            of.later = later.into_iter().collect();
            let is_copy = |item: &Item| match value_of(item) {
                Some(of) => reads_copy(&may, of),
                None => true,
            };
            of.copied = of.lists.iter().any(|(item, _)| is_copy(item));
        }
        want_back(std::slice::from_ref(stage), &mut after);
    }
    after
}

/// Puts [`Does::Listed`] at the end of the pipeline of a `mv-apply` for the columns whose lists
/// are asked for after it, where the pipeline would leave one as its element.
// unproved(pending #5243): which columns a later stage keeps the lists of; nothing is claimed of it
#[verus_verify(external_body)]
fn tell(inner: &mut Vec<Stage>, after: &BTreeSet<String>) {
    let mut lost = Lost {
        within: true,
        ..Lost::default()
    };
    let mut lets = LostLets::default();
    for stage in inner.iter() {
        lost.after(&stage.is, &mut lets);
    }
    let Some(end) = inner.last_mut() else {
        return;
    };
    let names = after.iter().filter(|name| lost.has(name)).cloned();
    if let Does::Listed(had) = &mut end.is {
        let names: Vec<String> = names.filter(|name| !had.contains(name)).collect();
        had.extend(names);
        return;
    }
    let names: Vec<String> = names.collect();
    if !names.is_empty() {
        let at = ByteSpan::new(end.at.end, end.at.end);
        let is = Does::Listed(names);
        inner.push(Stage { at, is });
    }
}

/// The names that the elements of a `mv-expand` or `mv-apply` stand under.
// unproved(pending #5243): what `mv-expand` reads, and no stage that is covered
#[verus_verify(external_body)]
pub(super) fn element_names(of: &Expand) -> Vec<&str> {
    let names = of.lists.iter().filter_map(|(item, _)| match &item.gives {
        Gives::Named(one, _) => Some(one.as_str()),
        Gives::Unnamed(of) => named(of),
        Gives::Several(..) => None,
    });
    names.collect()
}

/// [`carry`] into the tables of a `join` or a `union`.
// unproved(pending #5243): what `mv-expand` reads, and no stage that is covered
#[verus_verify(external_body)]
fn carry_into(of: &mut Does, wanted: &BTreeSet<String>) {
    match of {
        Does::Join(join) => {
            // `l1` after the `join` is the right's `l`.
            let mut wanted = wanted.clone();
            let before: Vec<String> = wanted
                .iter()
                .filter_map(|name| of_right(name).map(str::to_owned))
                .collect();
            wanted.extend(before);
            if let Some(right) = &mut join.right {
                carry(right, &wanted);
            }
        }
        Does::Union(union) => {
            for leg in &mut union.legs {
                carry(&mut leg.of, wanted);
            }
        }
        _ => {}
    }
}

/// Tells the tables written where they are used who reads them.
// unproved(pending #5243): what `mv-expand` reads, and no stage that is covered
#[verus_verify(external_body)]
fn carry(source: &mut Source, wanted: &BTreeSet<String>) {
    match &mut source.is {
        Primary::Of(of) | Primary::Once(of) => list_for(of, wanted),
        Primary::Union(union) => {
            for leg in &mut union.legs {
                carry(&mut leg.of, wanted);
            }
        }
        _ => {}
    }
}

/// Puts [`Does::Listed`] at the end of a table whose reader makes rows of these
/// columns, where the table can give one of them a list that is a copy, and marks
/// its stages again. A table of which nothing is copied stays as it is.
// unproved(pending #5243): what `mv-expand` reads, and no stage that is covered
#[verus_verify(external_body)]
pub(super) fn list_for(of: &mut Tabular, wanted: &BTreeSet<String>) {
    let had: &[String] = match of.stages.last() {
        Some(Stage {
            is: Does::Listed(had),
            ..
        }) => had,
        _ => &[],
    };
    let names: Vec<String> = wanted
        .iter()
        .filter(|&name| !had.contains(name) && may_copy(&of.source, &of.stages, name))
        .cloned()
        .collect();
    if names.is_empty() {
        return;
    }
    match of.stages.last_mut().map(|last| &mut last.is) {
        Some(Does::Listed(had)) => had.extend(names),
        _ => {
            let at = ByteSpan::new(of.at.end, of.at.end);
            let is = Does::Listed(names);
            of.stages.push(Stage { at, is });
        }
    }
    mark_copied(&mut of.source, &mut of.stages);
}

/// The columns of each `let`, by where the query writes it, whose lists its readers make rows of.
pub(super) type LetLists = BTreeMap<usize, BTreeSet<String>>;

/// What of `read`, which each table of the query has told of itself, concerns a `let` that can
/// give such a column a list that is a copy: from the last `let` back to the first, as one is
/// read by those after it.
// unproved(pending #5243): what `mv-expand` reads, and no stage that is covered
#[verus_verify(external_body)]
pub(super) fn listed_lets(query: &Query, mut read: LetLists) -> LetLists {
    let mut listed = LetLists::new();
    for one in query.lets.0.iter().rev() {
        let Some(table) = table_of(&one.of) else {
            continue;
        };
        let mut wanted = read.remove(&one.at.start).unwrap_or_default();
        if wanted.is_empty() {
            continue;
        }
        read_by_table(table, wanted.clone(), &mut read);
        wanted.retain(|name| may_copy(&table.source, &table.stages, name));
        if !wanted.is_empty() {
            listed.insert(one.at.start, wanted);
        }
    }
    listed
}

/// The table that a `let` is, or that a function gives.
// unproved(pending #5243): what `mv-expand` reads, and no stage that is covered
#[verus_verify(external_body)]
fn table_of(of: &Of) -> Option<&Tabular> {
    match of {
        Of::Table(of) => Some(of),
        Of::Function(function) => match &function.body {
            Body::Table(of) => Some(of),
            _ => None,
        },
        _ => None,
    }
}

/// What a table, whose reader makes rows of these, makes rows of in each `let`. A table in it
/// of which nothing is asked has told that already.
// unproved(pending #5243): what `mv-expand` reads, and no stage that is covered
#[verus_verify(external_body)]
pub(super) fn read_by_table(of: &Tabular, mut wanted: BTreeSet<String>, read: &mut LetLists) {
    read_by_stages(&of.stages, &mut wanted, read);
    read_by_source(&of.source, &wanted, read);
}

// unproved(pending #5243): what `mv-expand` reads, and no stage that is covered
#[verus_verify(external_body)]
fn read_by_stages(stages: &[Stage], wanted: &mut BTreeSet<String>, read: &mut LetLists) {
    for stage in stages.iter().rev() {
        match &stage.is {
            Does::Join(join) => {
                if let Some(right) = &join.right {
                    let mut wanted = wanted.clone();
                    let before: Vec<String> = wanted
                        .iter()
                        .filter_map(|name| of_right(name).map(str::to_owned))
                        .collect();
                    wanted.extend(before);
                    read_by_source(right, &wanted, read);
                }
            }
            Does::Union(union) => {
                for leg in &union.legs {
                    read_by_source(&leg.of, wanted, read);
                }
            }
            Does::Apply(_, inner, _) => read_by_stages(inner, &mut wanted.clone(), read),
            Does::Invoke(call) => read_by_let(&call.stands, wanted, read),
            _ => {}
        }
        want_back(std::slice::from_ref(stage), wanted);
    }
}

// unproved(pending #5243): what `mv-expand` reads, and no stage that is covered
#[verus_verify(external_body)]
fn read_by_source(of: &Source, wanted: &BTreeSet<String>, read: &mut LetLists) {
    if wanted.is_empty() {
        return;
    }
    let stands = match &of.is {
        Primary::Named(name) => &name.stands,
        Primary::Value(value) => match &value.says {
            Says::Name(name) => &name.stands,
            Says::Call(call) => &call.stands,
            _ => return,
        },
        Primary::Call(of) => match of.call() {
            Some(call) => &call.stands,
            None => return,
        },
        Primary::Of(of) | Primary::Once(of) => return read_by_table(of, wanted.clone(), read),
        Primary::Union(union) => {
            for leg in &union.legs {
                read_by_source(&leg.of, wanted, read);
            }
            return;
        }
        _ => return,
    };
    read_by_let(stands, wanted, read);
}

/// Notes the columns of a `let` whose lists are read.
// unproved(pending #5243): which columns a later stage keeps the lists of; nothing is claimed of it
#[verus_verify(external_body)]
fn read_by_let(stands: &Stands, wanted: &BTreeSet<String>, read: &mut LetLists) {
    if let (Stands::Let(one), false) = (stands, wanted.is_empty()) {
        let all = read.entry(one.at.start).or_default();
        all.extend(wanted.iter().cloned());
    }
}

/// Notes the same of the tables that a function of the query is given: it may ask for any.
// unproved(pending #5243): which columns a later stage keeps the lists of; nothing is claimed of it
pub(super) fn read_by_function(args: &[Argument], lets: &mut LostLets<'_>, read: &mut LetLists) {
    for one in args {
        let (Argument::Of(of) | Argument::Named(_, Some(of), _)) = one else {
            continue;
        };
        let (stands, lost) = match &of.says {
            Says::Name(Name {
                stands: stands @ Stands::Let(one),
                ..
            }) => match &one.of {
                Of::Table(table) => (stands, Lost::of_table(table, lets)),
                _ => continue,
            },
            Says::Call(call) if call.stands.function().is_some() => {
                (&call.stands, Lost::of_call(call, lets))
            }
            _ => continue,
        };
        read_by_let(stands, &lost.for_function(), read);
    }
}

/// Whether a value may be no more than a column of which `may_copy` says that it may be a copy
/// of another one: its name, or a call that is given it. A `split` and a `dynamic([…])` make a list of
/// their own, and a member or an element of a `dynamic` is read as it is.
fn reads_copy(may_copy: &dyn Fn(&str) -> bool, of: &Expr) -> bool {
    match &of.says {
        Says::Name(name) => !matches!(name.stands, Stands::Nothing) || may_copy(&name.text),
        Says::Plus(of) => reads_copy(may_copy, of),
        Says::Dynamic(_) | Says::Member(..) | Says::Index(..) => false,
        Says::Call(call) => {
            if !matches!(call.stands, Stands::Nothing)
                || call.args.is_empty()
                || matches!(call.name.as_str(), "column_ifexists" | "columnifexists")
            {
                return true;
            }
            call.name != "split"
                && call.args.iter().any(|one| match one {
                    Argument::Of(of) => reads_copy(may_copy, of),
                    _ => true,
                })
        }
        _ => may_be_a_column(of),
    }
}

/// Whether a column of this name may be a copy of another one after these stages.
fn may_copy(source: &Source, stages: &[Stage], name: &str) -> bool {
    stages.iter().any(|stage| gives_copy(&stage.is, name))
        || match &source.is {
            Primary::Named(Name { stands, .. }) => match stands {
                Stands::Nothing => false,
                Stands::Let(of) => match &of.of {
                    Of::Table(of) => may_copy(&of.source, &of.stages, name),
                    _ => true,
                },
                Stands::Given(_) => true,
            },
            Primary::Of(of) => may_copy(&of.source, &of.stages, name),
            Primary::Union(union) => union.legs.iter().any(|leg| table_gives(&leg.of, name)),
            _ => true,
        }
}

/// Whether a stage may give a column of this name the value of another as it is:
/// of another column, of an element of a list, or of a column of another table.
// unproved(pending #5243): what `mv-expand` reads, and no stage that is covered
fn gives_copy(of: &Does, name: &str) -> bool {
    match of {
        Does::Where(_)
        | Does::Serialize
        | Does::Reorder(..)
        | Does::Render
        | Does::Count(_)
        | Does::Take(..)
        | Does::Top(..)
        | Does::Sort(_)
        | Does::Fewer(..)
        | Does::As(..)
        | Does::Listed(_) => false,
        Does::Union(union) => union.legs.iter().any(|leg| table_gives(&leg.of, name)),
        Does::Join(join) => join.right.as_ref().is_none_or(|right| {
            table_gives(right, name) || of_right(name).is_some_and(|was| table_gives(right, was))
        }),
        Does::Expand(of) => gives_element(of, name),
        Does::Apply(of, stages, _) => {
            gives_element(of, name) || stages.iter().any(|stage| gives_copy(&stage.is, name))
        }
        Does::Extend(items) | Does::Project(items) | Does::Distinct(_, items) => {
            items.iter().any(|item| match &item.gives {
                Gives::Named(one, Some(of)) => one == name && may_be_a_column(of),
                Gives::Named(..) => false,
                Gives::Unnamed(of) => !matches!(of.says, Says::Name(_)),
                Gives::Several(..) => true,
            })
        }
        Does::Rename(pairs) => pairs.iter().any(|(new, _)| new == name),
        _ => true,
    }
}

/// Whether another table of a `join` or `union` may give a column of this name
/// such a value.
fn table_gives(of: &Source, name: &str) -> bool {
    may_copy(of, &[], name)
}

/// Whether an element of these lists may have this name.
// unproved(pending #5243): what `mv-expand` reads, and no stage that is covered
fn gives_element(of: &Expand, name: &str) -> bool {
    of.lists.iter().any(|(item, _)| match &item.gives {
        Gives::Named(one, _) => one == name,
        Gives::Unnamed(of) => named(of).is_none_or(|one| one == name),
        Gives::Several(..) => true,
    })
}

/// Whether a value may be no more than a column, by how it is written.
fn may_be_a_column(of: &Expr) -> bool {
    !matches!(
        of.says,
        Says::Literal(_)
            | Says::All(_)
            | Says::Any(_)
            | Says::Not(_)
            | Says::Compare(..)
            | Says::Between(..)
            | Says::Chain(..)
            | Says::Minus(_)
    )
}

/// The value that an item gives its column.
fn value_of(of: &Item) -> Option<&Expr> {
    match &of.gives {
        Gives::Named(_, of) => of.as_ref(),
        Gives::Unnamed(of) => Some(of),
        Gives::Several(..) => None,
    }
}

#[cfg(test)]
mod tests {
    use opentide_kql::{Catalog, Dialect};

    use super::*;
    use crate::kql::tree::Stage;
    use crate::kql::{profile, read};
    use crate::session::Session;

    fn text(of: &str) -> String {
        of.to_owned()
    }

    fn some() -> Copies {
        let mut some = Copies::of_source();
        some.of = vec![(text("f"), text("d")), (text("g"), text("e"))];
        some
    }

    /// The stages of a query, marked as they are read.
    fn stages(query: &str) -> Vec<Stage> {
        let mut session = Session::new(profile().unwrap(), query);
        let catalog = Catalog::for_workspace(Dialect::Sentinel, query);
        let tree = read::query(&mut session, query, Dialect::Sentinel, &catalog).unwrap();
        tree.body.stages
    }

    /// For each `mv-expand` and `mv-apply`: whether it reads a copy, and the columns
    /// that later stages make rows of.
    fn marks(query: &str) -> Vec<(bool, Vec<String>)> {
        let of = stages(query);
        let marked = of.iter().filter_map(|stage| match &stage.is {
            Does::Expand(of) | Does::Apply(of, ..) => Some((of.copied, of.later.clone())),
            _ => None,
        });
        marked.collect()
    }

    /// What a later stage makes rows of is wanted by each name it has on the way:
    /// through any value, an aggregate and a key, and the number that a `join` adds.
    #[test]
    fn a_wanted_column_is_followed_through_any_value() {
        for (query, names) in [
            (
                "T | extend x=iff(a, d, e) | mv-apply x on (where true)",
                vec!["a", "d", "e", "x"],
            ),
            (
                "T | summarize x=take_any(d) by k | mv-expand x",
                vec!["d", "x"],
            ),
            ("T | distinct d | mv-expand d", vec!["d"]),
            ("T | join (U) on k | mv-expand d1", vec!["d", "d1"]),
            ("T | mv-apply d on (mv-expand e)", vec!["d", "e"]),
        ] {
            let found: Vec<String> = wanted_by(&stages(query)).into_iter().collect();
            assert_eq!(found, names, "{query}");
        }
        assert_eq!(of_right("l12"), Some("l"));
        assert_eq!((of_right("l"), of_right("1")), (None, None));
    }

    fn note_at(place: usize, name: &str) -> Vec<(usize, Vec<String>)> {
        vec![(place, vec![text(name)])]
    }

    /// The columns that stages are told to keep the lists of, by the place of the note.
    fn kept(of: &[Stage]) -> Vec<(usize, Vec<String>)> {
        let notes = of
            .iter()
            .enumerate()
            .filter_map(|(i, stage)| match &stage.is {
                Does::Listed(names) => Some((i, names.clone())),
                _ => None,
            });
        notes.collect()
    }

    /// A stage that asks for the list of a column that an earlier one would leave as its element
    /// has a note before it; one that asks of a column with its list or of a member has none, nor
    /// has one that only asks whether an element of a list is there, or for its text.
    #[test]
    fn a_list_that_is_asked_for_later_is_kept() {
        let note = |i, name: &str| vec![(i, vec![text(name)])];
        for (query, notes) in [
            (
                "T | project-rename b=d | where array_length(b) > 1",
                note(1, "b"),
            ),
            (
                "T | project-rename b=d | extend c=b | extend n=c[0]",
                note(2, "c"),
            ),
            (
                "T | summarize b=take_any(d) by k | extend n=bag_keys(b)",
                note(1, "b"),
            ),
            (
                "T | summarize arg_max(t, *) by k | extend n=array_slice(d, 0, 1)",
                note(1, "d"),
            ),
            ("T | mv-expand d | extend n=set_union(d, e)", note(1, "d")),
            (
                "T | mv-apply d on (extend n=1) | summarize n=sum(array_length(d)) by k",
                note(1, "d"),
            ),
            ("T | extend b=d | where array_length(b) > 1", vec![]),
            ("T | project-rename b=d | where array_length(e) > 1", vec![]),
            ("T | project-rename b=d | extend n=b.a[0]", vec![]),
            (
                "T | project-rename b=d | where isnotempty(b) and tostring(b) == 'a'",
                note(1, "b"),
            ),
            (
                "T | summarize b=make_set(d) by k | extend n=tostring(b)",
                note(1, "b"),
            ),
            (
                "T | mv-expand d | extend b=d | project-rename c=b | where isnull(c)",
                note(3, "c"),
            ),
            ("T | mv-expand d | extend b=d | where isempty(b)", vec![]),
            (
                "T | mv-apply d on (project-rename b=d | where isnotnull(b))",
                vec![],
            ),
            (
                "T | project-rename b=d | where b == 'a' or b has 'a'",
                note(1, "b"),
            ),
            ("T | project-rename b=d | where b has 'a'", vec![]),
            (
                "T | project-rename b=d | summarize n=max(b), m=make_set(b) by k",
                vec![],
            ),
        ] {
            let query =
                query.replacen('T', "datatable(k:int, d:dynamic, e:dynamic, s:string)[]", 1);
            assert_eq!(kept(&stages(&query)), notes, "{query}");
        }
    }

    /// A column that is known to hold no list, and one that nobody knows the type of, has no note
    /// before a stage that compares it: a pipeline with a note is outside what is proved.
    #[test]
    fn a_column_that_may_hold_no_list_is_not_kept() {
        let table = "datatable(k:int, d:dynamic, s:string)[]";
        for query in [
            "T | project-rename b=s | where b == 'a'",
            "T | summarize c=count(), s=take_any(s) by k | where c > 5 and s == 'a'",
            "T | summarize c=dcount(d), m=max(k) by s | where c > 5 or m + 1 > 2",
            "T | project-rename b=d | extend t=tostring(b.x) | summarize c=count() by t | where t == 'a'",
            "T | summarize arg_max(k, *) by s | where s == 'a'",
        ] {
            let query = query.replacen('T', table, 1);
            assert_eq!(kept(&stages(&query)), vec![], "{query}");
        }
        for query in [
            "T_CL | project-rename b=d | where b == 'a'",
            "T_CL | summarize c=count(), s=take_any(s) by k | where c > 5 and s == 'a'",
            "SigninLogs | summarize c=count() by UserPrincipalName | where c > 5",
            "f() | summarize c=count() by x | where c > 5",
            "f(SigninLogs) | summarize c=count(), m=log(sum(y)) by x | where c > 5 and m > 1",
            "SigninLogs | invoke f() | summarize c=count() by x | where c > 5",
            "_Im_Dns() | summarize c=count() by SrcIpAddr | where c > 5",
            "table('SigninLogs') | summarize c=count() by UserPrincipalName | where c > 5",
            "f() | project t=tostring(x) | summarize t=take_any(t) by u=t | where t == 'a'",
        ] {
            assert_eq!(kept(&stages(query)), vec![], "{query}");
        }
    }

    /// What a `join`, a `union` and a function bring has lost what it lost there, a column of the
    /// right of a `join` under its number too.
    #[test]
    fn what_another_table_lost_is_lost() {
        let lost = "datatable(k:int, d:dynamic)[] | summarize d=take_any(d) by k";
        let own = "datatable(k:int, d:dynamic)[]";
        let asks = "array_length(d1)";
        for (query, notes) in [
            (
                format!("{own} | join ({lost}) on k | where {asks} > 1"),
                vec![(1, vec![text("d1")])],
            ),
            (
                format!("{own} | join ({own}) on k | where {asks} > 1"),
                vec![],
            ),
            (
                format!("{own} | join ({lost}) on k | where d1 == 'a'"),
                vec![(1, vec![text("d1")])],
            ),
            (
                format!("{own} | join ({lost}) on k | where k1 == 1"),
                vec![],
            ),
            (
                format!("{own} | union ({lost}) | where d == 'a'"),
                vec![(1, vec![text("d")])],
            ),
            (format!("{own} | union ({own}) | where d == 'a'"), vec![]),
            (
                format!("union ({own}), ({lost}) | where d == 'a'"),
                vec![(0, vec![text("d")])],
            ),
            (format!("union ({own}), ({own}) | where d == 'a'"), vec![]),
        ] {
            assert_eq!(kept(&stages(&query)), notes, "{query}");
        }
    }

    /// A value may be `dynamic` by what its names stand for, and an aggregate without a name of its
    /// own gives the column that Kusto names.
    #[test]
    fn what_a_name_stands_for_may_be_a_list() {
        let table = "datatable(k:int, d:dynamic)[]";
        for (query, notes) in [
            (
                format!(
                    "let v=dynamic(['x']); {table} | extend b=v | project-rename c=b | where c == 'x'"
                ),
                note_at(2, "c"),
            ),
            (
                format!(
                    "let today=(x:dynamic){{x}}; {table} | extend b=today(d) | project-rename c=b | where c == 'x'"
                ),
                note_at(2, "c"),
            ),
            (
                format!("{table} | summarize any(d) by k | where any_d == 'x'"),
                note_at(1, "any_d"),
            ),
            (
                format!(
                    "{table} | summarize max(k), count() by d | where max_k > 1 and count_ > 1"
                ),
                vec![],
            ),
        ] {
            assert_eq!(kept(&stages(&query)), notes, "{query}");
        }
    }

    /// Each way to compare, to convert or to compute asks, and so does a test of the whole text; a search for words does not.
    #[test]
    fn every_comparison_asks_for_the_list() {
        for (test, asks) in [
            ("b in ('a', 'b')", true),
            ("b !in ('a')", true),
            ("b between (1 .. 2)", true),
            ("1 between (b .. 2)", true),
            ("1 + 2 * b > 3", true),
            ("-b > 3", true),
            ("not(b == 1)", true),
            ("toint(b) > 3", true),
            ("b contains 'a'", false),
            ("b has_any ('a', 'b')", false),
            ("b startswith 'a'", true),
            ("b matches regex 'a'", true),
            ("b.x == 'a'", false),
        ] {
            let query =
                format!("datatable(k:int, d:dynamic)[] | project-rename b=d | where {test}");
            let notes = if asks {
                vec![(1, vec![text("b")])]
            } else {
                vec![]
            };
            assert_eq!(kept(&stages(&query)), notes, "{query}");
        }
    }

    /// A column that no row has any more says nothing of the column of that name of another
    /// table, and a renamed column of a type that holds no list needs no copy.
    #[test]
    fn a_column_that_is_gone_says_nothing_of_another() {
        let mut copies = Copies::of_source();
        copies.kept.push(text("d"));
        assert_eq!(copies.let_go(true), vec![text("d")]);
        assert!(copies.has_list("d"), "a list");
        let set = [
            (text("a"), Term::field("s", None)),
            (text("b"), Term::field("d", None)),
        ];
        let columns = [(text("s"), Type::Str), (text("d"), Type::Dyn)];
        let made = Copies::of_source().renamed(&set, &columns);
        assert!(matches!(made[0].1, Gets::List), "a text is as it came");
        assert!(matches!(&made[1].1, Gets::Copy(of) if of == "d"), "a copy");
    }

    /// The pipeline of a `mv-apply` keeps what it asks for, and so does the row around it.
    #[test]
    fn the_row_around_an_apply_keeps_a_list_that_is_asked_for_in_it() {
        let inner = |of: &[Stage]| match of.iter().find_map(|stage| match &stage.is {
            Does::Apply(_, inner, _) => Some(kept(inner)),
            _ => None,
        }) {
            Some(notes) => notes,
            None => panic!("no mv-apply"),
        };
        let direct = stages("T | mv-apply d on (where array_length(d) > 1)");
        assert_eq!(
            (kept(&direct), inner(&direct)),
            (vec![], vec![(0, vec![text("d")])])
        );
        let passed = stages("T | mv-apply d on (project z=e | where array_length(z) > 1)");
        // The name that the pipeline gives it is in the note too; the row has no such column.
        assert_eq!(kept(&passed), [(0, vec![text("e"), text("z")])]);
        assert_eq!(inner(&passed), [(1, vec![text("z")])]);
    }

    /// A list that an earlier stage made an element of, or that a joined table did,
    /// is read as a copy, and the earlier stage knows who reads its elements.
    #[test]
    fn an_element_of_an_expansion_is_a_copy_for_a_later_one() {
        let apply = "mv-apply d on (where true)";
        let twice = marks(&format!("T | mv-expand d | {apply}"));
        let d = || vec!["d".to_owned()];
        assert_eq!(twice, [(false, d()), (true, vec![])]);
        for before in [
            "join (T | mv-expand d) on k",
            "union (T | mv-apply d on (where true))",
            "mv-apply d on (where true)",
        ] {
            let query = format!("T | {before} | {apply}");
            assert!(marks(&query).last().unwrap().0, "{query}");
        }
        let plain = marks(&format!("T | mv-expand e | {apply}"));
        assert!(plain.iter().all(|(copied, _)| !copied), "{plain:?}");
        // An element stands under the name the item gives it, not that of its list.
        let named = marks(&format!("T | mv-expand d=x | {apply}"));
        assert!(named.last().unwrap().0, "{named:?}");
        let other = marks(&format!("T | mv-expand e=d | {apply}"));
        assert!(!other.last().unwrap().0, "{other:?}");
    }

    /// An expansion in a joined or united table knows who reads its elements
    /// outside it, also by the number that a `join` adds.
    #[test]
    fn a_joined_table_keeps_what_the_stages_after_it_make_rows_of() {
        for (query, later) in [
            (
                "T | join (T | mv-expand d) on k | mv-apply d on (where true)",
                "d",
            ),
            (
                "T | join (T | mv-expand d) on k | mv-apply d1 on (where true)",
                "d",
            ),
            (
                "T | union (T | mv-expand d) | mv-apply d on (where true)",
                "d",
            ),
            (
                "T | join (T | mv-expand d | project e=d) on k | mv-expand e",
                "d",
            ),
        ] {
            let of = stages(query);
            let right = match &of[0].is {
                Does::Join(join) => join.right.as_ref(),
                Does::Union(union) => union.legs.first().map(|leg| &leg.of),
                _ => None,
            };
            let Some(Primary::Of(table)) = right.map(|of| &of.is) else {
                panic!("{query}: no table in brackets");
            };
            let Does::Expand(expand) = &table.stages[0].is else {
                panic!("{query}: no mv-expand");
            };
            assert!(expand.later.contains(&text(later)), "{query}");
            let last = table.stages.last().map(|stage| &stage.is);
            assert!(matches!(last, Some(Does::Listed(_))), "{query}");
        }
    }

    /// A table of which nothing is copied stays as it is, and a `let` is told
    /// who reads it through the `let`s between.
    #[test]
    fn a_table_is_told_of_its_reader_only_where_it_may_copy() {
        let listed = |stages: &[Stage]| match stages.last().map(|stage| &stage.is) {
            Some(Does::Listed(names)) => names.clone(),
            _ => Vec::new(),
        };
        let of_lets = |query: &str| {
            let mut session = Session::new(profile().unwrap(), query);
            let catalog = Catalog::for_workspace(Dialect::Sentinel, query);
            let tree = read::query(&mut session, query, Dialect::Sentinel, &catalog).unwrap();
            let of = tree.own.iter().map(|one| match &one.of {
                Of::Table(table) => listed(&table.stages),
                _ => Vec::new(),
            });
            of.collect::<Vec<_>>()
        };
        let d = || vec![text("d")];
        let none = Vec::<String>::new;
        assert_eq!(
            of_lets("let A = T | mv-expand d; let B = A | where x; B | mv-apply d on (where true)"),
            [d(), d()]
        );
        assert_eq!(
            of_lets("let A = T | mv-expand e; let B = A | project d = e; B | mv-expand d"),
            [vec![text("e")], d()]
        );
        assert_eq!(
            of_lets("let A = T | where x; A | mv-apply d on (where true)"),
            [none()]
        );
        assert_eq!(of_lets("let A = T | mv-expand d; A | where x"), [none()]);
    }

    /// A column that is set anew has no list, is no copy, and has none.
    #[test]
    fn a_column_set_anew_is_no_copy_and_has_none() {
        let mut table = some();
        table.forget("d");
        assert!(!table.has_list("d") && table.has_list("e"));
        assert_eq!(table.of, [(text("g"), text("e"))]);
        table.forget("g");
        assert!(table.of.is_empty());
        table.kept = vec![text("a"), text("b")];
        table.forget("a");
        assert_eq!(table.kept, [text("b")]);
    }

    /// Where every other column stays, the copies are those that `after` leaves, with a
    /// column there for a copy or without one.
    #[test]
    fn the_copies_where_all_stay_are_those_of_any_stage() {
        let made = || {
            vec![
                (text("d"), Gets::Value),
                (text("h"), Gets::Copy(text("e"))),
                (text("l"), Gets::List),
            ]
        };
        for kept in [vec![], vec![text("e"), text("d")]] {
            let (mut one, mut other) = (some(), some());
            (one.kept, other.kept) = (kept.clone(), kept);
            one.all_stay(made());
            let held = other.after(made(), |_| true);
            assert!(held.is_empty());
            assert_eq!(one.of, [(text("g"), text("e")), (text("h"), text("e"))]);
            assert_eq!(one.of, other.of);
            assert_eq!(one.kept, other.kept);
            assert_eq!(one.others, other.others);
            assert!(!one.has_list("d") && one.has_list("l") && one.has_list("h"));
        }
    }

    /// Where only some other columns stay and no list is made rows of, the copies are those
    /// that `after` leaves, and nothing is held. Where one is, its source is held.
    #[test]
    fn the_copies_where_some_stay_are_those_of_any_stage() {
        let made = || vec![(text("h"), Gets::Copy(text("e"))), (text("l"), Gets::List)];
        let stay = [text("f"), text("d"), text("g")];
        let (mut one, mut other) = (some(), some());
        assert!(one.these_stay(made(), &stay).is_empty());
        let held = other.after(made(), |name| ["f", "d", "g"].contains(&name));
        assert!(held.is_empty());
        assert_eq!(one.of, [(text("f"), text("d"))]);
        assert_eq!(one.of, other.of);
        assert_eq!(one.others, other.others);
        assert!(one.kept.is_empty() && one.has_list("l"));

        let mut wants = some();
        wants.want(&Some(Rc::new(BTreeSet::from([text("h")]))));
        assert_eq!(wants.these_stay(made(), &stay), [text("e")]);
        assert_eq!(wants.kept, [text("e")]);
        assert_eq!(wants.of, [(text("f"), text("d")), (text("h"), text("e"))]);
    }

    /// Where some columns go and no list is made rows of, the copies are those that `after`
    /// leaves, and nothing is held. Where one is, its source is held.
    #[test]
    fn the_copies_where_some_go_are_those_of_any_stage() {
        let made = || vec![(text("h"), Gets::Copy(text("e"))), (text("l"), Gets::List)];
        let gone = [text("e"), text("f")];
        let (mut one, mut other) = (some(), some());
        assert!(one.these_go(made(), &gone).is_empty());
        let held = other.after(made(), |name| !["e", "f"].contains(&name));
        assert!(held.is_empty());
        assert!(one.of.is_empty());
        assert_eq!(one.of, other.of);
        assert_eq!(one.others, other.others);
        assert!(one.kept.is_empty() && one.has_list("l"));

        let mut wants = some();
        wants.want(&Some(Rc::new(BTreeSet::from([text("h")]))));
        assert_eq!(wants.these_go(made(), &gone), [text("e")]);
        assert_eq!(wants.kept, [text("e")]);
        assert_eq!(wants.of, [(text("h"), text("e"))]);
    }

    /// What a set column gets is told by its term: a column's own value, but for a hidden
    /// one's, a value that shows a list of one, or any other.
    #[test]
    fn what_a_column_gets_is_told_by_its_term() {
        let field = |name: &str| (text("x"), Term::field(name, None));
        let get = Term::call("get", vec![Term::field("d", None), Term::text("k")]);
        let sum = Term::call("lower", vec![Term::field("d", None)]);
        let set = [
            field("f"),
            field("sort::1"),
            (text("y"), get),
            (text("z"), sum),
        ];
        let made = some().made(&set);
        assert!(matches!(&made[0], (x, Gets::Copy(d)) if x == "x" && d == "d"));
        assert!(matches!(made[1].1, Gets::Value));
        // A member of a column read as a value has its own list, not those within.
        assert!(matches!(made[2].1, Gets::Top));
        assert!(matches!(made[3].1, Gets::Value));
    }

    /// A column has its lists at the top only until it is set anew, and so has a copy of it.
    #[test]
    fn a_column_with_its_own_list_alone_says_so() {
        let mut table = some();
        table.says_top("d");
        assert!(table.has_list("d") && !table.has_lists_within("d"));
        assert!(!table.has_lists_within("f") && table.has_lists_within("e"));
        let made = table.made(&[(text("h"), Term::held("d", None))]);
        assert!(matches!(made[0].1, Gets::Top));
        table.all_stay(made);
        assert!(!table.has_lists_within("h") && table.has_list("h"));
        table.says("d", true);
        assert!(table.has_lists_within("d"));
    }

    fn columns(names: &[&str]) -> Vec<(String, Type)> {
        names.iter().map(|name| (text(name), Type::Dyn)).collect()
    }

    /// Of a table whose columns have their lists, or have none, as `lists` says, but for
    /// those in `others`.
    fn known(lists: bool, others: &[&str]) -> Copies {
        Copies {
            lists,
            others: others.iter().map(|name| text(name)).collect(),
            ..Copies::none()
        }
    }

    fn lists_of(of: &Copies, names: &[&str]) -> Vec<bool> {
        names.iter().map(|name| of.has_list(name)).collect()
    }

    /// Beside each other, each column keeps what is known of it, the right's by its new
    /// name. Of a name that neither side is known to have, either may say that it has none.
    #[test]
    fn beside_each_other_a_column_keeps_its_list() {
        let left = known(true, &["a", "x"]);
        let right = known(true, &["b", "y", "z"]);
        let names = [(text("b"), text("b1")), (text("z"), text("z1"))];
        let after = columns(&["a", "b", "b1", "c"]);
        let made = Copies::beside(&left, &right, &after, 2, &names);
        let asked = ["a", "b", "b1", "c", "x", "y", "z1", "other"];
        assert_eq!(
            lists_of(&made, &asked),
            [false, true, false, true, false, false, false, true]
        );
    }

    /// Where one side says of the others that they have their lists and the other that
    /// they have none, only a column that is known to have its list is said to.
    #[test]
    fn beside_a_table_of_which_nothing_is_known_only_a_known_column_has_its_list() {
        let (source, none) = (known(true, &["a", "u"]), known(false, &["k", "v"]));
        let names = [(text("k"), text("k1"))];
        let after = columns(&["a", "b", "k1", "c"]);
        let made = Copies::beside(&source, &none, &after, 2, &names);
        let asked = ["a", "b", "k1", "c", "u", "v", "other"];
        assert_eq!(
            lists_of(&made, &asked),
            [false, true, true, false, false, false, false]
        );
        let names = [(text("c"), text("c1"))];
        let after = columns(&["k", "d", "a", "c1"]);
        let made = Copies::beside(&none, &source, &after, 2, &names);
        let asked = ["k", "d", "a", "c1", "u", "v", "other"];
        assert_eq!(
            lists_of(&made, &asked),
            [true, false, false, true, false, false, false]
        );
    }

    /// Beside each other, two tables of which nothing else is known say nothing of a column
    /// that neither has any more.
    #[test]
    fn beside_each_other_a_column_that_is_gone_has_no_list() {
        let (left, right) = (known(false, &["a", "x"]), known(false, &["b", "y"]));
        let made = Copies::beside(&left, &right, &columns(&["a", "b"]), 1, &[]);
        assert_eq!(
            lists_of(&made, &["a", "b", "x", "y"]),
            [true, true, false, false]
        );
    }

    /// A copy stays one beside another table. One of the right's is renamed with its
    /// source, and is none where it or its source is no column of the right's own.
    #[test]
    fn beside_each_other_a_copy_stays_with_its_source() {
        let mut left = known(true, &["f"]);
        left.of = vec![(text("f"), text("d"))];
        let mut right = known(true, &["g", "h", "i"]);
        right.of = vec![
            (text("g"), text("e")),
            // The source goes, as a key of `lookup` does.
            (text("h"), text("k")),
            // The copy goes.
            (text("i"), text("e")),
        ];
        let names = [
            (text("g"), text("g1")),
            (text("e"), text("e1")),
            (text("i"), text("key::i")),
        ];
        let after = columns(&["d", "f", "k", "g1", "e1", "h"]);
        let made = Copies::beside(&left, &right, &after, 3, &names);
        assert_eq!(made.of, [(text("f"), text("d")), (text("g1"), text("e1"))]);
        assert_eq!(
            lists_of(&made, &["f", "g1", "e1", "h"]),
            [true, true, true, false]
        );
        assert!(made.kept.is_empty() && made.wanted.is_none());
    }

    fn table(names: &[&str], open: bool, copies: Copies) -> Table {
        let plan = crate::form::Plan::values(Vec::new(), Vec::new());
        let mut table = Table::new(plan, columns(names), open);
        table.copies = copies;
        table
    }

    /// Under one another, a column has its list where it has it in each table that may
    /// have it: a closed one that does not know the column does not count, an open one
    /// counts by what it says of the others.
    #[test]
    fn under_one_another_a_column_has_its_list_where_every_table_that_may_have_it_has() {
        let closed = || {
            [
                table(&["a", "b", "c"], false, known(true, &["b", "gone"])),
                table(&["a", "c", "d"], false, known(false, &["a", "d"])),
            ]
        };
        let made = Copies::under(&closed());
        let asked = ["a", "b", "c", "d", "gone", "other"];
        assert_eq!(
            lists_of(&made, &asked),
            [true, false, false, true, false, false]
        );

        let [one, two] = closed();
        let open = table(&[], true, known(true, &["d"]));
        let made = Copies::under(&[one, two, open]);
        assert_eq!(
            lists_of(&made, &asked),
            [true, false, false, false, true, true]
        );

        let two_open = [
            table(&["a"], true, known(true, &[])),
            table(&["b"], true, known(false, &["b"])),
        ];
        let made = Copies::under(&two_open);
        assert_eq!(lists_of(&made, &["a", "b", "other"]), [false, true, false]);
    }

    /// A copy is none after a `union`, and has no list of its own. A column that the
    /// `union` names anew has none either.
    #[test]
    fn under_one_another_no_column_is_a_copy() {
        let mut copied = known(true, &["f"]);
        copied.of = vec![(text("f"), text("d"))];
        copied.kept = vec![text("k")];
        let mut made = Copies::under(&[table(&["d", "f"], false, copied)]);
        assert!(made.of.is_empty() && made.kept.is_empty() && made.wanted.is_none());
        assert_eq!(lists_of(&made, &["d", "f"]), [true, false]);
        made.forget_renamed(&[(text("d"), text("was"))]);
        assert!(!made.has_list("d"));
    }
}
