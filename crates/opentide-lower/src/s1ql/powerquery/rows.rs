//! The commands that make rows of rows one for one, or keep some of them: `filter`,
//! `columns`, `let`, `sort`, `limit` and `parse`, and what an expression reads of the
//! whole table.

use opentide_core::ByteSpan;
use opentide_s1ql::hunt::{Flag, Piece, Set, Stage, Whole, Window};
use opentide_s1ql::reading::{Part, Says};

use crate::form::{Agg, Aggregate, Frame, From, Keys as Per, Limit, Plan, Term, Why, int};
use crate::words::{DropKeep, Maps};

use super::super::kind::kind_of;
use super::super::lists::groups;
use super::super::{aside, inside};
use super::order::{has, size};
use super::{Known, Making, Refused};

/// The most rows a query gives, whatever its `limit`.
const MOST_RESULTS: u32 = 100_000;

/// The rows `limit` with no number keeps.
const LIMIT_ROWS: u32 = 10;

/// The most fields one format of `parse` may name.
const FIELDS_MOST: usize = 32;

/// The largest value that is written a second time. A larger one is a column of its own
/// first.
const MOST_COPIED: usize = 48;

/// The names of the columns that are set.
// unproved(no-decision): it lists the names
pub(super) fn names(sets: &[Set]) -> Vec<String> {
    let mut names = Vec::with_capacity(sets.len());
    let mut i = 0;
    while i < sets.len() {
        names.push(sets[i].name.clone());
        i += 1;
    }
    names
}

/// Whether every column that a command makes has a name, and each a name of its
/// own. What a query gives otherwise is not known here.
// unproved(pending #5247): a hunt's stages come next
pub(super) fn named_once(names: &[String]) -> bool {
    let mut i = 0;
    while i < names.len() {
        if names[i].is_empty() {
            return false;
        }
        let mut j = 0;
        while j < i {
            if names[j] == names[i] {
                return false;
            }
            j += 1;
        }
        i += 1;
    }
    true
}

/// The columns that a format takes.
// unproved(no-decision): it lists the names
pub(super) fn captured(pieces: &[Piece]) -> Vec<String> {
    let mut names = Vec::new();
    let mut i = 0;
    while i < pieces.len() {
        if let Piece::Column(name, _) = &pieces[i] {
            names.push(name.clone());
        }
        i += 1;
    }
    names
}

/// The regular expression of a format, and each column with the group that holds
/// it. `second` takes the other candidate of what no page says.
// unproved(vendor): what a placeholder takes is SentinelOne's
pub(super) fn pattern(of: &[Piece], second: bool) -> (String, Vec<(String, usize)>) {
    let mut out = String::new();
    let mut fields = Vec::new();
    let mut group: usize = 0;
    let mut i = 0;
    while i < of.len() {
        match &of[i] {
            Piece::Text(text) => {
                group = group.saturating_add(groups(text));
                out.push_str(text);
            }
            Piece::Column(name, flag) => {
                group = group.saturating_add(1);
                fields.push((name.clone(), group));
                let inner = match flag {
                    Flag::Digits => "\\d+",
                    Flag::Identifier if second => "[A-Za-z_][A-Za-z0-9_]*",
                    Flag::Identifier => "\\w+",
                    Flag::Unsaid if second => "\\S*",
                    // At the end of the format a lazy match would take nothing.
                    Flag::Unsaid if i + 1 == of.len() => ".*",
                    Flag::Unsaid => ".*?",
                    Flag::Regex(inner) => inner,
                };
                if let Flag::Regex(inner) = flag {
                    group = group.saturating_add(groups(inner));
                }
                out.push('(');
                out.push_str(inner);
                out.push(')');
            }
        }
        i += 1;
    }
    (out, fields)
}

/// Whether a format has a column of which no page says what it takes.
// unproved(no-decision): it looks for one flag
fn unsaid(of: &[Piece]) -> bool {
    let mut i = 0;
    while i < of.len() {
        if matches!(of[i], Piece::Column(_, Flag::Unsaid)) {
            return true;
        }
        i += 1;
    }
    false
}

/// How many of a command's aggregates over the table each is made of, one inside the
/// other. One inside another stands before it.
// unproved(pending #5247): a hunt's stages come next
fn levels(windows: &[Window]) -> Vec<usize> {
    let mut levels: Vec<usize> = Vec::with_capacity(windows.len());
    for window in windows {
        let mut level = 0;
        let mut open: Vec<&Part> = window.of.iter().collect();
        while let Some(next) = open.pop() {
            if let Says::Column(name, _) = &next.says {
                for (inner, below) in windows.iter().zip(&levels) {
                    if inner.column == *name {
                        level = level.max(below.saturating_add(1));
                    }
                }
            }
            open.extend(inside(next));
        }
        levels.push(level);
    }
    levels
}

impl Making<'_, '_> {
    /// A value of a command that only copies, orders or is a key.
    // unproved(no-decision): the value of one part
    pub(super) fn kept(&mut self, part: &Part, found: &[Term]) -> Term {
        aside(part, self.session);
        self.lower(found).kept(part)
    }

    /// Sets columns beside those of a table.
    // unproved(no-decision): none are no command
    pub(super) fn with(&self, plan: Plan, set: Vec<(String, Term)>, at: ByteSpan) -> Plan {
        if set.is_empty() {
            return plan;
        }
        plan.map(set).at(self.session.place(at), self.session.via())
    }

    /// Puts what a command's expressions read of the whole table below it, an aggregate
    /// after those it reads.
    // unproved(pending #5247): a hunt's stages come next
    pub(super) fn windowed(
        &mut self,
        plan: Plan,
        known: &mut Known,
        stage: &Stage,
        found: &[Term],
    ) -> Plan {
        let at = stage.at;
        let levels = levels(&stage.windows);
        let mut plan = plan;
        let mut left = stage.windows.len();
        let mut level: usize = 0;
        while left > 0 {
            let mut all = Vec::new();
            let mut so_far = Vec::new();
            let mut unread = Vec::new();
            for (window, of) in stage.windows.iter().zip(&levels) {
                if *of != level {
                    continue;
                }
                left = left.saturating_sub(1);
                match self.table_wide(window, found) {
                    Some(of) => {
                        let of = of.at(self.session.place(at), self.session.via());
                        if window.so_far {
                            so_far.push(of);
                        } else {
                            all.push(of);
                        }
                    }
                    None => {
                        let of = self.box_term(&window.name, Why::Unsupported, at);
                        unread.push((window.column.clone(), of));
                    }
                }
            }
            plan = self.with(plan, unread, at);
            plan = self.over(plan, known, all, Frame::All, at);
            plan = self.over(plan, known, so_far, Frame::Rows(None, Some(0)), at);
            level = level.saturating_add(1);
        }
        plan
    }

    /// One aggregate over the table; `None` where it has no value to read.
    // unproved(pending #5247): a hunt's stages come next
    fn table_wide(&mut self, of: &Window, found: &[Term]) -> Option<Aggregate> {
        let mut value = None;
        if let Some(part) = &of.of {
            value = Some(self.computed(part, found));
        }
        let gives = match (of.gives, value) {
            (Whole::Count, _) => Agg::Rows,
            (Whole::Sum, Some(value)) => Agg::Sum(value),
            (Whole::Min, Some(value)) => Agg::Min(value),
            (Whole::Max, Some(value)) => Agg::Max(value),
            (Whole::Mean, Some(value)) => Agg::Avg(value),
            _ => return None,
        };
        let made = Aggregate::new(&of.column, gives);
        // The sum of nothing is 0.
        Some(if matches!(of.gives, Whole::Sum) {
            made.with("empty", int(0))
        } else {
            made
        })
    }

    /// The aggregates of one reach, in the order of the table.
    // unproved(pending #5247): a hunt's stages come next
    fn over(
        &mut self,
        plan: Plan,
        known: &mut Known,
        aggs: Vec<Aggregate>,
        frame: Frame,
        at: ByteSpan,
    ) -> Plan {
        if aggs.is_empty() {
            return plan;
        }
        let plan = self.ordered(plan, known, at);
        let order = self.order(known, at);
        plan.window(Per::None, order, frame, aggs)
            .at(self.session.place(at), self.session.via())
    }

    /// `filter x`: the rows that meet it.
    // unproved(pending #5247): a hunt's stages come next
    pub(super) fn filter(
        &mut self,
        plan: Plan,
        known: &mut Known,
        stage: &Stage,
        part: &Part,
        found: &[Term],
    ) -> Plan {
        aside(part, self.session);
        let meets = self.lower(found).holds(part, true);
        let plan = self.windowed(plan, known, stage, found);
        plan.filter(meets)
            .at(self.session.place(stage.at), self.session.via())
    }

    /// `columns a, b = x`: these columns and no others.
    // unproved(pending #5247): a hunt's stages come next
    pub(super) fn columns(
        &mut self,
        plan: Plan,
        known: &mut Known,
        stage: &Stage,
        sets: &[Set],
        found: &[Term],
    ) -> Result<Plan, Refused> {
        if !named_once(&names(sets)) {
            return Err((plan, "columns", Why::Unsupported));
        }
        let mut set = Vec::with_capacity(sets.len());
        let mut i = 0;
        while i < sets.len() {
            set.push((sets[i].name.clone(), self.kept(&sets[i].value, found)));
            i += 1;
        }
        let plan = self.windowed(plan, known, stage, found);
        // What orders the rows stays beside them.
        let mut keep = Vec::new();
        self.carried(known, &mut set, &mut keep, stage.at);
        Ok(plan
            .project(set, keep)
            .at(self.session.place(stage.at), self.session.via()))
    }

    /// `let a = x`: new columns beside the row's own.
    // unproved(pending #5247): a hunt's stages come next
    pub(super) fn assign(
        &mut self,
        plan: Plan,
        known: &mut Known,
        stage: &Stage,
        sets: &[Set],
        expand: &[String],
        found: &[Term],
    ) -> Result<Plan, Refused> {
        let names = names(sets);
        if !named_once(&names) {
            return Err((plan, "let", Why::Unsupported));
        }
        let mut set = Vec::with_capacity(sets.len());
        let mut expanded = Vec::new();
        let mut i = 0;
        while i < sets.len() {
            let name = &sets[i].name;
            let made = if has(expand, name) {
                expanded.push((name.clone(), name.clone()));
                self.computed(&sets[i].value, found)
            } else {
                self.kept(&sets[i].value, found)
            };
            set.push((name.clone(), made));
            i += 1;
        }
        let plan = self.windowed(plan, known, stage, found);
        let plan = self.shield(plan, known, &names, stage.at);
        let mut plan = plan
            .map(set)
            .at(self.session.place(stage.at), self.session.via());
        if !expanded.is_empty() {
            // Measured: an empty array leaves no row.
            plan = plan
                .expand(expanded, DropKeep::Drop, DropKeep::Drop, Maps::One)
                .at(self.session.place(stage.at), self.session.via());
        }
        Ok(plan)
    }

    /// `sort a, -b`: each key is a column of its own.
    // unproved(pending #5247): a hunt's stages come next
    pub(super) fn sort(
        &mut self,
        plan: Plan,
        known: &mut Known,
        stage: &Stage,
        keys: &[(Part, bool)],
        found: &[Term],
    ) -> Plan {
        let at = stage.at;
        let mut values = Vec::new();
        let mut set = Vec::with_capacity(keys.len());
        let mut i = 0;
        while i < keys.len() {
            let part = &keys[i].0;
            let kind = kind_of(part);
            let value = self.kept(part, found);
            let value = self.once(value, kind.is_none(), i, at, &mut values);
            set.push((format!("$sort{i}"), self.sort_term(value, kind, at)));
            i += 1;
        }
        let plan = self.windowed(plan, known, stage, found);
        let plan = self.with(plan, values, at);
        plan.map(set).at(self.session.place(at), self.session.via())
    }

    /// A value that a command writes `twice`: one that is large is a column of its own
    /// before the command, which `n` tells from the others.
    // unproved(pending #5247): a hunt's stages come next
    pub(super) fn once(
        &self,
        value: Term,
        twice: bool,
        n: usize,
        at: ByteSpan,
        values: &mut Vec<(String, Term)>,
    ) -> Term {
        if !twice || size(value.draft()) <= MOST_COPIED {
            return value;
        }
        let column = format!("$value{n}");
        let read = self.term_at(Term::field(&column, None), at);
        values.push((column, value));
        read
    }

    /// `limit n`, 10 with no number: the first rows in the order of the table.
    // unproved(pending #5247): a hunt's stages come next
    pub(super) fn limit(
        &mut self,
        plan: Plan,
        known: &mut Known,
        number: Option<u32>,
        at: ByteSpan,
    ) -> Plan {
        let limit = match number {
            Some(n) => Limit::stated(n),
            None => Limit::by(From::Default, LIMIT_ROWS),
        };
        let plan = self.ordered(plan, known, at);
        let order = self.order(known, at);
        let mut plan = plan
            .keep(limit, Per::None, order)
            .at(self.session.place(at), self.session.via());
        if number.is_some_and(|n| n > MOST_RESULTS) && !self.nolimit {
            let order = self.order(known, at);
            plan = plan
                .keep(Limit::by(From::Engine, MOST_RESULTS), Per::None, order)
                .at(self.session.place(at), self.session.via());
        }
        plan
    }

    /// `parse "format" from x`: the columns that the format takes of a text.
    // unproved(pending #5247): a hunt's stages come next
    pub(super) fn parse(
        &mut self,
        plan: Plan,
        known: &mut Known,
        stage: &Stage,
        source: &Part,
        pieces: &[Piece],
        found: &[Term],
    ) -> Result<Plan, Refused> {
        let at = stage.at;
        let names = captured(pieces);
        // Two placeholders of one name would set one column twice.
        if names.is_empty() || names.len() > FIELDS_MOST || !named_once(&names) {
            return Err((plan, "parse", Why::Closed));
        }
        let (first, fields) = pattern(pieces, false);
        let (second, _) = pattern(pieces, true);
        let open = (first != second).then(|| {
            let name = if unsaid(pieces) {
                "placeholder"
            } else {
                "identifier-pattern"
            };
            self.session.profile.unknown(name)
        });
        let text = self.computed(source, found);
        let mut set = Vec::with_capacity(fields.len());
        let mut i = 0;
        while i < fields.len() {
            let (name, group) = &fields[i];
            let made = match &open {
                Some(why) => {
                    let one = self.capture(text.again(), &first, *group, at);
                    let other = self.capture(text.again(), &second, *group, at);
                    Term::open(why, one, other)
                }
                None => self.capture(text.again(), &first, *group, at),
            };
            set.push((name.clone(), self.term_at(made, at)));
            i += 1;
        }
        let plan = self.windowed(plan, known, stage, found);
        let plan = self.shield(plan, known, &names, at);
        Ok(plan.map(set).at(self.session.place(at), self.session.via()))
    }

    // unproved(vendor): the dialect of the pattern is Java's
    fn capture(&self, text: Term, pattern: &str, group: usize, at: ByteSpan) -> Term {
        let case = self.lower(&[]).folding(false);
        let group = i64::try_from(group).unwrap_or(i64::MAX);
        let made = Term::call("capture", vec![text])
            .with("pattern", pattern)
            .with("dialect", "java")
            .with("case", case)
            .with("group", int(group));
        self.term_at(made, at)
    }
}
