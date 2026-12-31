//! `KEEP`, `DROP` and `RENAME`.
//!
//! Verus: pending #5242

use opentide_core::ByteSpan;
use opentide_esql::reading::{Pattern, Rename};

use super::expr::{Column, Columns, Lower};
use super::plan_is_at;
use super::value::stored;
use crate::form::{Plan, Term};
use crate::words::BoxRows;

impl Lower<'_> {
    /// Whether a name fits a pattern: the texts between its stars.
    // unproved(pending #5242)
    pub(super) fn fits(name: &str, pattern: &[String]) -> bool {
        let Some((first, pieces)) = pattern.split_first() else {
            return false;
        };
        let Some(mut rest) = name.strip_prefix(first.as_str()) else {
            return false;
        };
        let Some((last, pieces)) = pieces.split_last() else {
            return rest.is_empty();
        };
        for piece in pieces {
            match rest.split_once(piece.as_str()) {
                Some((_, after)) => rest = after,
                None => return false,
            }
        }
        rest.ends_with(last.as_str())
    }

    /// The names and the patterns a command lists, a pattern as the texts between its stars;
    /// `None` where one has a parameter.
    // unproved(pending #5242)
    pub(super) fn patterns(of: &[Pattern]) -> Option<(Vec<String>, Vec<Vec<String>>)> {
        let (mut names, mut patterns) = (Vec::new(), Vec::new());
        for one in of {
            let name = one.name.clone()?;
            if one.pieces.len() > 1 {
                patterns.push(one.pieces.clone());
            } else {
                names.push(name);
            }
        }
        Some((names, patterns))
    }

    // unproved(pending #5242)
    pub(super) fn keep_columns(&mut self, plan: Plan, at: ByteSpan, of: &[Pattern]) -> Plan {
        let Some((mut names, patterns)) = Self::patterns(of) else {
            let args = self.texts(of.iter().map(|one| one.at));
            return self.boxed_stage(at, "keep", args, BoxRows::Each, vec![plan], None);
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
        names.sort_unstable();
        names.dedup();
        let every = patterns.iter().any(|p| p.iter().all(String::is_empty));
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

    // unproved(pending #5242)
    pub(super) fn drop_columns(&mut self, plan: Plan, at: ByteSpan, of: &[Pattern]) -> Plan {
        let Some((names, patterns)) = Self::patterns(of) else {
            let args = self.texts(of.iter().map(|one| one.at));
            return self.boxed_stage(at, "drop", args, BoxRows::Each, vec![plan], None);
        };
        let gone = |name: &str| {
            names.iter().any(|n| n == name) || patterns.iter().any(|p| Self::fits(name, p))
        };
        if gone("@timestamp") {
            self.env.clock = false;
        }
        let mut drop: Vec<String> = names.iter().map(|n| stored(n)).collect();
        let mut left = Columns::default();
        for (name, column) in self.env.columns.list() {
            if !gone(name) {
                left.insert(name.clone(), column.clone());
            } else if column.stored == stored(name) && !drop.contains(&column.stored) {
                drop.push(column.stored.clone());
            }
        }
        self.env.columns = left;
        drop.sort_unstable();
        let plan = plan.without(drop);
        if self.env.open && !patterns.is_empty() {
            return plan.with("drop_like", names_of(&like(&patterns)));
        }
        plan
    }

    // unproved(pending #5242)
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

/// The patterns of names as a module writes them.
// unproved(pending #5242)
pub(super) fn like(patterns: &[Vec<String>]) -> Vec<String> {
    let mut like: Vec<String> = patterns.iter().map(|p| stored(&p.join("*"))).collect();
    like.sort_unstable();
    like.dedup();
    like
}

// unproved(pending #5242)
pub(super) fn names_of(of: &[String]) -> crate::form::Json {
    crate::form::list(of.iter().map(|n| crate::form::text(n)).collect())
}
