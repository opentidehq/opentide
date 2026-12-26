//! The order of a table: what it is made of, how it becomes columns of its own, and
//! what a key of it reads.

use crate::form::{Choice, Constant, Json, Op, Order, Predicate, Term};
use crate::words::{Case, Dir, Place, Truth};
use opentide_core::ByteSpan;

use super::super::kind::Kind;
use super::{Keys, Known, Making};
use crate::form::Plan;

/// Whether a list has a name.
// unproved(pending #5247): a hunt's stages come next
pub(super) fn has(names: &[String], name: &str) -> bool {
    let mut i = 0;
    while i < names.len() {
        if names[i] == name {
            return true;
        }
        i += 1;
    }
    false
}

/// Whether a column is one of the module's own, which no command writes over.
// unproved(pending #5247): a hunt's stages come next
fn hidden(name: &str) -> bool {
    name.starts_with('$')
}

/// How many values a value holds.
// unproved(pending #5247): it only bounds what is written twice
pub(super) fn size(of: &Json) -> usize {
    let mut count: usize = 0;
    let mut open = vec![of];
    while let Some(next) = open.pop() {
        count = count.saturating_add(1);
        match &next.kind {
            opentide_mir::Kind::List(items) => {
                let mut i = 0;
                while i < items.len() {
                    open.push(&items[i]);
                    i += 1;
                }
            }
            opentide_mir::Kind::Object(members) => {
                let mut i = 0;
                while i < members.len() {
                    open.push(&members[i].1);
                    i += 1;
                }
            }
            _ => {}
        }
    }
    count
}

impl Making<'_, '_> {
    /// What a key of an order is: a text ignores letter case.
    // unproved(pending #5247): a hunt's stages come next
    pub(super) fn sort_term(&self, of: Term, kind: Option<Kind>, at: ByteSpan) -> Term {
        if matches!(kind, Some(Kind::Number | Kind::Time | Kind::Bool)) {
            return of;
        }
        let why = self.session.profile.unknown("case-mapping");
        let case = Choice::open(&why, Case::Simple, Case::Full);
        if matches!(kind, Some(Kind::Text)) {
            let made = Term::call("lower", vec![of]).with("case", case);
            return self.term_at(made, at);
        }
        let read = self.term_at(Term::call("type_of", vec![of.again()]), at);
        let string = self.term_at(Term::constant(Constant::Text("string".to_owned())), at);
        let text = Predicate::test(read, Op::Eq(None), vec![string], Truth::False);
        let text = self.pred_at(text, at);
        let lower = self.term_at(Term::call("lower", vec![of.again()]).with("case", case), at);
        let made = Term::choose(vec![(text, lower)], Some(of));
        self.term_at(made, at)
    }

    /// An order over keys, a null's place in it being open.
    // unproved(pending #5247): a hunt's stages come next
    pub(super) fn order_of(&self, keys: Vec<(Term, Dir)>) -> Order {
        let why = self.session.profile.unknown("null-order");
        let mut made = Vec::with_capacity(keys.len());
        for (by, dir) in keys {
            let place = Choice::open(&why, Place::First, Place::Last);
            made.push((by, Choice::of(dir), place));
        }
        Order(made)
    }

    /// The order of a table whose keys are columns. The page shows the null of a
    /// `group` before its other keys; no page places it in a `sort`.
    // unproved(pending #5247): a hunt's stages come next
    pub(super) fn order(&self, known: &Known, at: ByteSpan) -> Order {
        let Keys::Columns(columns) = &known.keys else {
            return Order::default();
        };
        let mut keys = Vec::with_capacity(columns.len());
        let mut i = 0;
        while i < columns.len() {
            let read = self.term_at(Term::field(&columns[i].0, None), at);
            keys.push((read, columns[i].1));
            i += 1;
        }
        if known.sorted {
            return self.order_of(keys);
        }
        let mut made = Vec::with_capacity(keys.len());
        for (by, dir) in keys {
            made.push((by, Choice::of(dir), Choice::of(Place::First)));
        }
        Order(made)
    }

    /// Writes the keys of a `group` as columns of their own, where a command needs
    /// the order that they are.
    // unproved(pending #5247): a hunt's stages come next
    pub(super) fn ordered(&self, plan: Plan, known: &mut Known, at: ByteSpan) -> Plan {
        let Keys::Grouped(keys) = &known.keys else {
            return plan;
        };
        let mut set = Vec::with_capacity(keys.len());
        let mut columns = Vec::with_capacity(keys.len());
        let mut i = 0;
        while i < keys.len() {
            let name = format!("$order{i}");
            let read = self.term_at(Term::field(&keys[i].0, None), at);
            set.push((name.clone(), self.sort_term(read, keys[i].1, at)));
            columns.push((name, Dir::Asc));
            i += 1;
        }
        known.keys = Keys::Columns(columns);
        if set.is_empty() {
            return plan;
        }
        plan.map(set).at(self.session.place(at), self.session.via())
    }

    /// Keeps the order as it is where a command writes over a column that it reads.
    // unproved(pending #5247): a hunt's stages come next
    pub(super) fn shield(
        &self,
        plan: Plan,
        known: &mut Known,
        names: &[String],
        at: ByteSpan,
    ) -> Plan {
        let mut read = false;
        match &known.keys {
            Keys::Grouped(keys) => {
                let mut i = 0;
                while i < keys.len() {
                    read = read || has(names, &keys[i].0);
                    i += 1;
                }
                if read {
                    return self.ordered(plan, known, at);
                }
                plan
            }
            Keys::Columns(columns) => {
                let mut set = Vec::new();
                let mut kept = Vec::with_capacity(columns.len());
                let mut i = 0;
                while i < columns.len() {
                    let (name, dir) = (&columns[i].0, columns[i].1);
                    if !hidden(name) && has(names, name) {
                        let copy = format!("$keep{i}");
                        let of = self.term_at(Term::field(name, None), at);
                        set.push((copy.clone(), of));
                        kept.push((copy, dir));
                        read = true;
                    } else {
                        kept.push((name.clone(), dir));
                    }
                    i += 1;
                }
                if !read {
                    return plan;
                }
                known.keys = Keys::Columns(kept);
                plan.map(set).at(self.session.place(at), self.session.via())
            }
        }
    }

    /// The columns of the order, for a command that keeps no other ones: those of
    /// the module's own are kept, and the others are set to one.
    // unproved(pending #5247): a hunt's stages come next
    pub(super) fn carried(
        &self,
        known: &Known,
        set: &mut Vec<(String, Term)>,
        keep: &mut Vec<String>,
        at: ByteSpan,
    ) {
        match &known.keys {
            Keys::Grouped(keys) => {
                let mut i = 0;
                while i < keys.len() {
                    let read = self.term_at(Term::field(&keys[i].0, None), at);
                    set.push((format!("$keep{i}"), self.sort_term(read, keys[i].1, at)));
                    i += 1;
                }
            }
            Keys::Columns(columns) => {
                let mut i = 0;
                while i < columns.len() {
                    let name = &columns[i].0;
                    if hidden(name) {
                        keep.push(name.clone());
                    } else {
                        let read = self.term_at(Term::field(name, None), at);
                        set.push((format!("$keep{i}"), read));
                    }
                    i += 1;
                }
            }
        }
    }
}

/// The names that the order's columns have after a command that keeps no other
/// ones, as `Making::carried` sets them.
// unproved(pending #5247): a hunt's stages come next
pub(super) fn carried_keys(keys: &Keys) -> Vec<(String, Dir)> {
    let mut made = Vec::new();
    match keys {
        Keys::Grouped(keys) => {
            let mut i = 0;
            while i < keys.len() {
                made.push((format!("$keep{i}"), Dir::Asc));
                i += 1;
            }
        }
        Keys::Columns(columns) => {
            let mut i = 0;
            while i < columns.len() {
                let (name, dir) = (&columns[i].0, columns[i].1);
                if hidden(name) {
                    made.push((name.clone(), dir));
                } else {
                    made.push((format!("$keep{i}"), dir));
                }
                i += 1;
            }
        }
    }
    made
}
