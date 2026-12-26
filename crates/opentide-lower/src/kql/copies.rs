//! Which columns are copies of another. A list of one in a column reads as its
//! element, so `project f=d` gives `f` the element where Kusto gives it the list,
//! and only `d` still has the list. `mv-expand f` has to read `d`: a copy knows
//! its column, and one that the query takes away stays in the rows until the
//! last `mv-expand` that reads a copy of it.
//!
//! Verus: pending #5243

use std::collections::BTreeSet;
use std::rc::Rc;

use super::tabular::field_of;
use super::tree::{Argument, Does, Expr, Gives, Item, Says, Stage};
use crate::form::Term;

/// What is known of the copies among a table's columns.
#[derive(Default, Clone)]
pub(super) struct Copies {
    /// Each copy, with the column that has the value as it came.
    of: Vec<(String, String)>,
    /// The columns that are in the rows for their copies alone: the query has no
    /// such column any more.
    kept: Vec<String>,
    /// The columns whose lists a later stage makes rows of.
    wanted: Rc<BTreeSet<String>>,
}

impl Copies {
    /// The column that has this one's value as it came: itself, or what it copies.
    pub(super) fn source<'a>(&'a self, name: &'a str) -> &'a str {
        let found = self.of.iter().find(|(copy, _)| copy == name);
        found.map_or(name, |(_, source)| source)
    }

    /// Says which columns the stages from here on make rows of.
    pub(super) fn want(&mut self, wanted: &Rc<BTreeSet<String>>) {
        self.wanted = Rc::clone(wanted);
    }

    /// A column has another value now.
    pub(super) fn forget(&mut self, name: &str) {
        self.of
            .retain(|(copy, source)| copy != name && source != name);
        self.kept.retain(|kept| kept != name);
    }

    /// The copies that columns set to these terms are.
    pub(super) fn made(&self, set: &[(String, Term)]) -> Vec<(String, String)> {
        set.iter()
            .filter_map(|(name, term)| {
                let source = self.source(field_of(term)?);
                Some((name.clone(), source.to_owned()))
            })
            .collect()
    }

    /// The copies after a stage that sets columns, `made` among them, and leaves of
    /// the others those that `stays` holds of. It gives the columns that have to
    /// stay all the same, for a copy whose list is made rows of later.
    pub(super) fn after(
        &mut self,
        made: Vec<(String, String)>,
        set: &[String],
        stays: impl Fn(&str) -> bool,
    ) -> Vec<String> {
        self.of
            .retain(|(copy, _)| !set.contains(copy) && stays(copy));
        self.of.extend(made);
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

    /// Takes the columns out that are in the rows for a copy: all of them, or those
    /// that have no copy left.
    pub(super) fn let_go(&mut self, all: bool) -> Vec<String> {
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

/// The columns whose lists some stage makes rows of, by each name that they have on
/// the way there.
pub(super) fn wanted(stages: &[Stage]) -> BTreeSet<String> {
    let mut found = BTreeSet::new();
    for stage in stages.iter().rev() {
        match &stage.is {
            Does::Expand(of) | Does::Apply(of, ..) => {
                let names = of.lists.iter().filter_map(|(item, _)| copied(item));
                found.extend(names.map(str::to_owned));
            }
            _ if found.is_empty() => {}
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
