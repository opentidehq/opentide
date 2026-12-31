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

use super::convert::is_exact;
use super::tabular::field_of;
use super::tree::{Argument, Does, Expr, Gives, Item, Says, Stage};
use crate::form::Term;

/// What a stage gives a column.
#[verus_verify]
pub(super) enum Gets {
    /// What the column of this name has.
    Copy(String),
    /// A value of which a list of one is told from its element.
    List,
    /// Any other value.
    Value,
}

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
    /// The columns whose lists a later stage makes rows of.
    wanted: Rc<BTreeSet<String>>,
    /// Whether a column has its lists as they came, but for those in `others`.
    /// Nothing is known of most tables, and then it is said to have none.
    lists: bool,
    /// The columns of which the opposite holds.
    others: BTreeSet<String>,
}

verus! {

impl Copies {
    /// Whether no column is in the rows for its copies alone.
    pub(in crate::kql) closed spec fn keeps_none(self) -> bool {
        self.kept@.len() == 0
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
            wanted: Rc::default(),
            lists: false,
            others: BTreeSet::new(),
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

    /// Says which columns the stages from here on make rows of.
    #[verus_spec(
        ensures
            final(self).keeps_none() == old(self).keeps_none(),
    )]
    pub(super) fn want(&mut self, wanted: &Rc<BTreeSet<String>>) {
        self.wanted = Rc::clone(wanted);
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
}

impl Copies {
    /// Whether a list of one is told from its element in the column that has this
    /// one's value as it came.
    pub(super) fn has_list(&self, name: &str) -> bool {
        self.lists != self.others.contains(self.source(name))
    }

    /// Says whether a column has its lists.
    pub(super) fn says(&mut self, name: &str, has_list: bool) {
        if self.lists == has_list {
            self.others.remove(name);
        } else {
            self.others.insert(name.to_owned());
        }
    }

    /// The column that has this one's value as it came: itself, or what it copies.
    pub(super) fn source<'a>(&'a self, name: &'a str) -> &'a str {
        let found = self.of.iter().find(|(copy, _)| copy == name);
        found.map_or(name, |(_, source)| source)
    }

    /// A column has another value now, which may have been read from a list of one.
    pub(super) fn forget(&mut self, name: &str) {
        self.says(name, false);
        self.of
            .retain(|(copy, source)| copy != name && source != name);
        self.kept.retain(|kept| kept != name);
    }

    /// What columns set to these terms get. A hidden column is no source: the
    /// stages after it take its name for others.
    pub(super) fn made(&self, set: &[(String, Term)]) -> Vec<(String, Gets)> {
        set.iter()
            .map(|(name, term)| {
                let gets = match field_of(term).map(|of| self.source(of)) {
                    Some(source) if !source.contains("::") => Gets::Copy(source.to_owned()),
                    None if is_exact(term.draft()) => Gets::List,
                    _ => Gets::Value,
                };
                (name.clone(), gets)
            })
            .collect()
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
        self.of
            .retain(|(copy, _)| !set.contains(copy) && stays(copy));
        for (name, gets) in made {
            self.says(&name, matches!(gets, Gets::List));
            if let Gets::Copy(source) = gets {
                self.of.push((name, source));
            }
        }
        let mut held: Vec<String> = Vec::new();
        let wanted = &self.wanted;
        self.of.retain(|(copy, source)| {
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
        self.kept.retain(|kept| !set.contains(kept) && stays(kept));
        self.kept.extend(held.iter().cloned());
        held
    }
}

/// The columns whose lists some stage makes rows of, by each name that they have on
/// the way there.
// unproved(pending #5243): what `mv-expand` reads, and no stage that is covered
#[verus_verify(external_body)]
pub(super) fn wanted(stages: &[Stage]) -> BTreeSet<String> {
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
