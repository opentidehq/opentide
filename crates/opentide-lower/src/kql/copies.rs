//! Which columns still have their lists, and which are copies of another. A list
//! of one in a column reads as its element, so `project f=d` gives `f` the element
//! where Kusto gives it the list, and only `d` still has the list. `mv-expand f`
//! has to read `d`: a copy knows its column, and one that the query takes away
//! stays in the rows until the last `mv-expand` that reads a copy of it. `mv-apply`
//! asks besides whether a column has its list: an element that was a list of one
//! is one row, even where it is a bag.
//!
//! Verus: pending #5243

use std::collections::BTreeSet;
use std::rc::Rc;

use vstd::prelude::*;

use super::as_list::keeps_its_lists;
use super::convert::is_exact;
#[cfg(verus_keep_ghost)]
use super::staged::{expands, lemma_expands};
use super::tabular::field_of;
use super::tree::{
    Argument, Does, Expand, Expr, Gives, Item, Name, Of, Primary, Says, Source, Stage, Stands,
};
use super::types::{Table, Type};
use crate::form::{Term, under};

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
        }
        gone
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
// unproved(pending #5243): what `mv-expand` reads, and no stage that is covered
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
// unproved(pending #5243): what `mv-expand` reads, and no stage that is covered
#[verus_verify(external_body)]
fn top_under(tables: &[Table]) -> BTreeSet<String> {
    let all = tables.iter().flat_map(|table| table.copies.top.iter());
    all.cloned().collect()
}

// unproved(pending #5243): what `mv-expand` reads, and no stage that is covered
#[verus_verify(external_body)]
fn note_top(top: &mut BTreeSet<String>, name: &str) {
    top.insert(name.to_owned());
}

// unproved(pending #5243): what `mv-expand` reads, and no stage that is covered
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
    for stage in stages.iter().rev() {
        match &stage.is {
            Does::Expand(of) | Does::Apply(of, ..) => {
                let names = of.lists.iter().filter_map(|(item, _)| copied(item));
                found.extend(names.map(str::to_owned));
            }
            Does::Rename(pairs) => {
                for (new, old) in pairs {
                    if found.contains(new) {
                        found.insert(old.clone());
                    }
                }
            }
            Does::Extend(items) | Does::Project(items) => {
                for item in items {
                    if let Gives::Named(name, _) = &item.gives
                        && found.contains(name)
                        && let Some(source) = copied(item)
                    {
                        found.insert(source.to_owned());
                    }
                }
            }
            _ => {}
        }
    }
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
pub(super) fn mark_copied(source: &Source, stages: &mut [Stage]) {
    for i in 0..stages.len() {
        let (before, rest) = stages.split_at_mut(i);
        if let Some(Stage {
            is: Does::Expand(of) | Does::Apply(of, ..),
            ..
        }) = rest.first_mut()
        {
            let is_copy = |item: &Item| match value_of(item) {
                Some(of) => reads_copy(source, before, of),
                None => true,
            };
            of.copied = of.lists.iter().any(|(item, _)| is_copy(item));
        }
    }
}

/// Whether a value may be no more than a column that is a copy of another one after these
/// stages: its name, or a call that is given it. A `split` and a `dynamic([…])` make a list of
/// their own, and a member or an element of a `dynamic` is read as it is.
fn reads_copy(source: &Source, before: &[Stage], of: &Expr) -> bool {
    match &of.says {
        Says::Name(name) => {
            !matches!(name.stands, Stands::Nothing) || may_copy(source, before, &name.text)
        }
        Says::Plus(of) => reads_copy(source, before, of),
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
                    Argument::Of(of) => reads_copy(source, before, of),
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
            Primary::Union(_) => false,
            _ => true,
        }
}

/// Whether a stage may give a column of this name the value of another as it is.
fn gives_copy(of: &Does, name: &str) -> bool {
    match of {
        Does::Where(_)
        | Does::Serialize
        | Does::Reorder
        | Does::Render
        | Does::Count(_)
        | Does::Take(..)
        | Does::Top(..)
        | Does::Sort(_)
        | Does::Fewer(..)
        | Does::As(..)
        | Does::Union(_)
        | Does::Join(_)
        | Does::Expand(_) => false,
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
    use super::*;

    fn text(of: &str) -> String {
        of.to_owned()
    }

    fn some() -> Copies {
        let mut some = Copies::of_source();
        some.of = vec![(text("f"), text("d")), (text("g"), text("e"))];
        some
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
