//! The commands.

use super::assigned::all_whole;
#[cfg(verus_keep_ghost)]
use super::assigned::{
    evaluated, lemma_eval, lemma_evaluated_eased, lemma_evaluated_more, lemma_evaluated_none,
};
use super::columns::Columns;
use super::expression::{groups, is, macro_box, matches, swapped, timed, unless_empty};
#[cfg(verus_keep_ghost)]
use super::flows::cols_of;
use super::pins::put;
use super::plain::{At, Cut, Does, Opt, Pipeline, Search, SortKey, Stage, Tested, Word, WordKind};
use super::read::{flag, quoted, unescaped};
#[cfg(verus_keep_ghost)]
use super::staged::{lemma_where, stage_said, told_stage};
use super::statistics::glob;
use super::table::{Clock, Column, Kind, Running, Table, number, own, whole};
use super::{Lowering, Made, plan};
use crate::form::{
    Agg, Aggregate, Argument, Constant, From as Who, Json, Keys, Limit, Op, Plan, Predicate, Term,
};
use crate::profile::Lowers;
use crate::words::{
    As, BoxRows, Case, Clash, Dialect, DropKeep, JoinKind, Maps, MissingKey, OnEmpty, Truth,
};
use vstd::prelude::*;

/// `limits.conf`, `[subsearch] maxout`.
pub(super) const MOST_OF_A_SUBSEARCH: u32 = 10_000;
/// `limits.conf`, `[join] subsearch_maxout`, and `append`'s `maxout`.
const MOST_OF_A_JOIN: u32 = 50_000;
/// What `sort` keeps when it is given no number.
const MOST_SORTED: u32 = 10_000;

/// Whether a lookup names a table, keys and outputs, and no output twice. A
/// text without a character is no name. One
/// without them takes every column of a table that the search does not list.
// unproved(pending #5244)
fn fits(name: &str, keys: &[(String, String)], outputs: &[(String, String)]) -> bool {
    let twice = (outputs.iter().enumerate())
        .any(|(i, (_, alias))| outputs[..i].iter().any(|(_, other)| other == alias));
    let unnamed = (keys.iter().chain(outputs)).any(|(of, alias)| of.is_empty() || alias.is_empty());
    !name.is_empty() && !keys.is_empty() && !outputs.is_empty() && !twice && !unnamed
}

/// The commands that write the rows somewhere and pass them on.
const WRITES: [&str; 7] = [
    "outputlookup",
    "outputcsv",
    "collect",
    "summaryindex",
    "sumindex",
    "stash",
    "sendemail",
];

#[verus_verify]
impl Lowering<'_> {
    /// One stage over the rows before it.
    #[verus_spec(r =>
        ensures
            stage_said(*old(self), table, *final(self), r.table, *of, first),
    )]
    pub(super) fn stage(&mut self, of: &Stage, table: Table, first: bool) -> Made {
        let done = match &of.does {
            Does::Where(_) => self.where_stage(of, table),
            Does::Eval(_) => self.eval_stage(of, table),
            _ => Err(table),
        };
        match done {
            Ok(table) => Made {
                table,
                left_out: None,
            },
            Err(table) => self.other_stage(of, table, first),
        }
    }

    /// `where`: the rows for which its condition is true. Without a condition the table is as it
    /// was.
    #[verus_spec(r =>
        ensures
            match r {
                Ok(to) => forall|first: bool| stage_said(*old(self), table, *final(self), to, *of, first),
                Err(from) => !(of.does matches Does::Where(_) && told_stage(cols_of(table), *of)),
            },
    )]
    fn where_stage(&mut self, of: &Stage, table: Table) -> Result<Table, Table> {
        let Does::Where(Some(test)) = &of.does else {
            return Err(table);
        };
        proof_decl! { let ghost from = table; }
        proof_decl! { let ghost c = *test; }
        let test = self.test(test, &table);
        proof_decl! { let ghost told = test; }
        let to = table.filtered(test);
        proof! {
            assert forall|first: bool| stage_said(*old(self), from, *self, to, *of, first) by {
                lemma_where(*old(self), from, *self, to, *of, first, c, told);
            }
        }
        Ok(to)
    }

    /// `eval`: each assignment writes one column, and reads what those before it wrote.
    #[verus_spec(r =>
        ensures
            match r {
                Ok(to) => forall|first: bool| stage_said(*old(self), table, *final(self), to, *of, first),
                Err(from) => !(of.does matches Does::Eval(_) && told_stage(cols_of(table), *of)),
            },
    )]
    fn eval_stage(&mut self, of: &Stage, table: Table) -> Result<Table, Table> {
        let Does::Eval(Some(all)) = &of.does else {
            return Err(table);
        };
        if !all_whole(all.as_slice()) {
            return Err(table);
        }
        proof_decl! { let ghost (was, from, parts) = (*self, table, all@); }
        proof! { lemma_evaluated_none(*self, table, parts); }
        let mut table = table;
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= all@.len(),
                all@ == parts,
                all@.len() > 0,
                forall|k: int| 0 <= k < all@.len() ==> (#[trigger] all@[k]).value is Some,
                evaluated(was, from, *self, table, parts, i as nat),
            decreases all@.len() - i,
        ))]
        while i < all.len() {
            let one = &all[i];
            let Some(of) = &one.value else {
                return Err(table);
            };
            proof_decl! { let ghost (me, before) = (*self, table); }
            let made = self.value(of, &table);
            proof_decl! { let ghost told = made; }
            let column = Column {
                kind: made.kind,
                list: made.list,
                evaluated: true,
            };
            proof_decl! { let ghost column_said = column; }
            table = put(table, &one.name, made.term, column);
            proof! {
                lemma_evaluated_more(
                    was, from, me, before, *self, table, parts, i as nat, told, column_said,
                );
            }
            i += 1;
            if i < all.len() {
                // The last map is the stage's.
                proof_decl! { let ghost (me, bare) = (*self, table); }
                let placed = Table {
                    plan: table.plan.at(one.at.span, &one.at.via),
                    columns: table.columns,
                    closed: table.closed,
                    clock: table.clock,
                    arrival: table.arrival,
                    order: table.order,
                };
                proof_decl! { let ghost at = placed; }
                table = Table {
                    plan: self.session.eased(placed.plan),
                    columns: placed.columns,
                    closed: placed.closed,
                    clock: placed.clock,
                    arrival: placed.arrival,
                    order: placed.order,
                };
                proof! {
                    lemma_evaluated_eased(was, from, me, bare, at, *self, table, parts, i as nat);
                }
            }
        }
        proof! {
            assert forall|first: bool| stage_said(was, from, *self, table, *of, first) by {
                lemma_eval(was, from, *self, table, *of, first, parts);
            }
        }
        Ok(table)
    }

    /// A stage of a kind of which nothing is promised.
    // unproved(pending #5244)
    #[verus_verify(external_body)]
    fn other_stage(&mut self, of: &Stage, table: Table, first: bool) -> Made {
        let name = of.name.as_str();
        match &of.does {
            Does::Search(search) => {
                return self.search_stage(search.as_ref(), table, first).into();
            }
            Does::Macro(called) => {
                let of = macro_box(called, Vec::new());
                let inputs = if first { Vec::new() } else { vec![table.plan] };
                return Table::unknown(Plan::boxed(of, inputs, BoxRows::Any)).into();
            }
            _ => {}
        }
        let profile = self.session.profile;
        match profile.row("command", name).map(|r| &r.lowers) {
            Some(Lowers::Nothing(_)) => {
                return Made {
                    table,
                    left_out: Some("it changes how the results are shown or run, and no alert"),
                };
            }
            // What `regex` tests is written as an option is.
            Some(Lowers::Code(_))
                if name == "regex" || WRITES.contains(&name) || self.options_known(name, of) =>
            {
                match self.coded_stage(name, of, table, first) {
                    Ok(made) => return made,
                    Err(table) => return self.box_stage(name, of, table, first).into(),
                }
            }
            _ => {}
        }
        self.box_stage(name, of, table, first).into()
    }
}

impl Lowering<'_> {
    /// Whether the profile has every option a stage writes, as one the code
    /// reads or one that changes nothing.
    // unproved(pending #5244)
    fn options_known(&self, name: &str, of: &Stage) -> bool {
        of.options.iter().all(|option| {
            // The value is one word. A condition in it would be lost.
            if option.joins {
                return false;
            }
            let row = format!("{name}:{}", option.name);
            matches!(
                self.session.profile.row("option", &row).map(|r| &r.lowers),
                Some(Lowers::Code(_) | Lowers::Nothing(_))
            )
        })
    }

    /// A stage as a box, with what is known of its answer.
    // unproved(pending #5244)
    fn box_stage(&mut self, name: &str, of: &Stage, table: Table, first: bool) -> Table {
        let args = Self::box_arguments(of);
        let boxed = self.boxed("command", name, args);
        let row = self.session.profile.row("command", name);
        // The commands that add columns to each row, or leave some out, say so in
        // `gives`; which columns is what their arguments name.
        let each = match row.and_then(|r| r.gives.as_deref()) {
            Some("each") => Some(BoxRows::Each),
            Some("some") => Some(BoxRows::Some),
            _ => None,
        };
        let Some(rows) = each.filter(|_| !first) else {
            let inputs = if first { Vec::new() } else { vec![table.plan] };
            return Table::unknown(Plan::boxed(boxed, inputs, BoxRows::Any));
        };
        // A column without a name is none that a box can say it sets.
        let sets = self
            .sets(name, of)
            .filter(|all| all.iter().all(|n| !n.is_empty()));
        let plan = Plan::boxed(boxed, vec![table.plan], rows);
        let mut after = Table { plan, ..table };
        if let Some(sets) = sets {
            after.plan = after.plan.sets(sets.iter().map(|n| own(n)).collect());
            for column in &sets {
                after.set(column, Column::TEXT);
            }
        } else {
            after.closed = false;
            after.columns = Columns::new();
            if after.clock == Clock::Own {
                // The event's own time stays, whatever the stage adds.
            } else {
                after.clock = Clock::Column;
            }
        }
        if name != "spath" && name != "iplocation" {
            after.order = Running::Unknown;
        }
        after
    }

    /// The columns a boxed stage sets, where its text says all of them.
    // unproved(pending #5244)
    fn sets(&self, name: &str, of: &Stage) -> Option<Vec<String>> {
        let option = |name: &str| option(of, name).map(str::to_owned);
        match name {
            "iplocation" => {
                if option("allfields").is_some_and(|v| v != "false" && v != "f") {
                    return None;
                }
                let prefix = option("prefix").unwrap_or_default();
                let all = ["City", "Country", "Region", "lat", "lon"];
                Some(all.iter().map(|n| format!("{prefix}{n}")).collect())
            }
            "addinfo" => Some(
                ["min_time", "max_time", "sid", "search_time"]
                    .iter()
                    .map(|n| format!("info_{n}"))
                    .collect(),
            ),
            "spath" => {
                let path = option("path").or_else(|| match &of.does {
                    Does::Spath(first) => first.clone(),
                    _ => None,
                });
                option("output").or(path).map(|n| vec![n])
            }
            "makemv" => match &of.does {
                Does::Makemv(makemv) => makemv.field.clone().map(|n| vec![n]),
                _ => None,
            },
            _ => None,
        }
    }

    // unproved(pending #5244)
    fn box_arguments(of: &Stage) -> Vec<Argument> {
        of.given
            .iter()
            .map(|(name, written)| match name {
                Some(name) => Argument::Named(name.clone(), Term::text(written)),
                None => Argument::Of(Term::text(written)),
            })
            .collect()
    }

    /// The events, which `index=` and the other terms narrow.
    // unproved(pending #5244)
    fn search_stage(&mut self, search: Option<&Search>, table: Table, first: bool) -> Table {
        let table = if first {
            Table::events(plan(&["events".to_owned()]))
        } else {
            table
        };
        let Some(search) = search else {
            return table.with(|plan| plan.filter(Predicate::literal(Truth::True)));
        };
        self.loose = !first;
        let test = search.terms.as_ref().map(|t| self.search_test(t, &table));
        let test = test.unwrap_or_else(|| Predicate::literal(Truth::True));
        let table = if first {
            self.window(table, search, false)
        } else {
            table
        };
        self.timed.clear();
        table.with(|plan| plan.filter(test))
    }

    // unproved(pending #5244)
    #[expect(clippy::too_many_lines, reason = "one arm for each command")]
    fn coded_stage(
        &mut self,
        name: &str,
        of: &Stage,
        table: Table,
        first: bool,
    ) -> Result<Made, Table> {
        let option = |name: &str| option(of, name);
        let made = match name {
            "stats" | "chart" if first => return Err(table),
            "stats" | "chart" => self.stats(of, table)?,
            "eventstats" => self.eventstats(of, table)?,
            "streamstats" => self.streamstats(of, table)?,
            "top" | "rare" => self.top(name == "top", of, table)?,
            // It makes its own rows: after another stage, Splunk refuses it.
            "tstats" if !first => return Err(table),
            "tstats" => self.tstats(of, table)?,
            "bin" | "bucket" | "discretize" => self.bin(of, table)?,
            "table" | "fields" => return self.columns(name == "table", of, table),
            "rename" => self.rename(of, table)?,
            "regex" => self.regex(of, table)?,
            "rex" | "erex" => self.rex(of, table)?,
            "fillnull" => self.fillnull(of, table)?,
            "head" | "tail" => self.head(name == "head", of, table)?,
            "reverse" => {
                let order = match table.order {
                    Running::By(keys) => {
                        Running::By(keys.into_iter().map(|(t, d)| (t, !d)).collect())
                    }
                    Running::Unknown => Running::Unknown,
                };
                return Ok(Made {
                    table: Table { order, ..table },
                    left_out: Some("an order is written in the stage that reads it"),
                });
            }
            "sort" => return self.sort(of, table),
            "dedup" => self.dedup(of, table)?,
            "makemv" => {
                let Does::Makemv(makemv) = &of.does else {
                    return Err(table);
                };
                let (Some(by), Some(field), true) =
                    (&makemv.by, &makemv.field, of.options.is_empty())
                else {
                    return Err(table);
                };
                if by.is_empty() {
                    return Err(table);
                }
                let read = self.field(field, &table).plain();
                let cut = Term::call("split", vec![read, Term::text(by)]).with("lists", "each");
                let some = is(Term::element("it"), Op::Eq(None), Term::text("")).negated();
                let kept = Term::call("list_filter", vec![cut])
                    .with("as", "it")
                    .with("where", some);
                // Where none is left the field stays, with no value: `mvexpand` drops such a row, and
                // keeps one without the field (measured).
                self.emptied = true;
                put(table, field, kept, Column::TEXT)
            }
            "nomv" => {
                let Does::Nomv(Some(field)) = &of.does else {
                    return Err(table);
                };
                if !table.column(field).evaluated {
                    return Err(table);
                }
                let read = self.field(field, &table).plain();
                let one = Term::call("join", vec![read, Term::text("\n")]);
                put(table, field, one, Column::one(Kind::Text))
            }
            "mvexpand" => {
                let limit = option("limit");
                let (Does::Mvexpand(Some(field)), None | Some("0")) = (&of.does, limit) else {
                    return Err(table);
                };
                self.mvexpand(field, &of.at, table)
            }
            "append" | "join" => self.with_subsearch(of, table)?,
            // Splunk refuses it after some stages, such as `head`, and adds its
            // rows to those before it after others, such as `eval` (measured).
            "multisearch" if !first => return Err(table),
            "multisearch" => {
                let Does::Multisearch(Some(parts)) = &of.does else {
                    return Err(table);
                };
                if parts.len() < 2 {
                    return Err(table);
                }
                let tables: Vec<Table> = parts.iter().flatten().map(|p| self.pipeline(p)).collect();
                union(tables)
            }
            "lookup" => self.lookup(of, table)?,
            "inputlookup" if first => self.inputlookup(of, table)?,
            "makeresults" if first => {
                let count = match option("count").map(str::parse::<usize>) {
                    None => 1,
                    Some(Ok(n)) if n <= 1000 => n,
                    Some(_) => return Err(table),
                };
                if !matches!(of.does, Does::Makeresults(false)) {
                    return Err(table);
                }
                let rows = (0..count).map(|_| vec![Term::now()]).collect();
                let plan = Plan::values(vec!["_time".to_owned()], rows);
                let columns = Columns::one("_time", Column::one(Kind::Time));
                Table::of(plan, columns, Running::Unknown)
            }
            "strcat" => {
                let Does::Strcat(words) = &of.does else {
                    return Err(table);
                };
                let Some((into, parts)) = words.split_last() else {
                    return Err(table);
                };
                let parts: Vec<Term> = parts
                    .iter()
                    .map(|part| match part.kind {
                        WordKind::Quoted => Term::text(&part.name),
                        _ => self.field(&part.name, &table).plain(),
                    })
                    .collect();
                let made = Term::call("concat", parts).with("missing", "");
                put(table, &into.name, made, Column::one(Kind::Str))
            }
            "convert" => self.convert(of, table)?,
            _ if WRITES.contains(&name) => {
                // A test run of `collect` writes nothing and changes the rows.
                if option("testmode").is_some() {
                    return Err(table);
                }
                // A connective is no part of where the rows go, and a `write`
                // would leave it out.
                let Does::Writes(writes) = &of.does else {
                    return Err(table);
                };
                if writes.joins {
                    return Err(table);
                }
                let target = match name {
                    "outputlookup" => writes.table.clone(),
                    _ => option("index")
                        .map(str::to_owned)
                        .or_else(|| writes.argument.clone()),
                };
                let target = format!("{name}:{}", target.unwrap_or_default());
                table.with(|plan| plan.write(target.trim_end_matches(':')))
            }
            _ => return Err(table),
        };
        Ok(made.into())
    }

    // unproved(pending #5244)
    fn columns(&mut self, only: bool, of: &Stage, table: Table) -> Result<Made, Table> {
        let Does::Columns(columns) = &of.does else {
            return Err(table);
        };
        let Some(names) = &columns.names else {
            return Err(table);
        };
        let drops = !only && columns.minus;
        let all = names.iter().any(|n| n == "*");
        if all && !drops {
            return Ok(Made {
                table,
                left_out: Some("`*` keeps every column"),
            });
        }
        if names.is_empty() || names.iter().any(String::is_empty) {
            return Err(table);
        }
        let mut chosen: Vec<String> = Vec::new();
        for name in names {
            if name.contains('*') {
                if !table.closed {
                    // What `_*` hides is Splunk's own, and no result has it.
                    if drops && name == "_*" {
                        chosen.extend(["_raw", "_time", "_indextime"].map(str::to_owned));
                        continue;
                    }
                    return Err(table);
                }
                chosen.extend(
                    table
                        .columns
                        .names()
                        .iter()
                        .filter(|c| glob(c, name))
                        .cloned(),
                );
            } else {
                chosen.push(name.clone());
            }
        }
        let mut table = table;
        if drops {
            table = pinned(table, |read| chosen.iter().any(|n| own(n) == read));
            for name in &chosen {
                table.unset(name);
            }
            return Ok(table
                .with(|plan| plan.without(chosen.iter().map(|n| own(n)).collect()))
                .into());
        }
        if !only {
            // `fields` leaves the two that every event has.
            for name in ["_time", "_raw"] {
                if table.may_have(name) && !chosen.iter().any(|c| c == name) {
                    chosen.push(name.to_owned());
                }
            }
        }
        Ok(self.project(chosen, only, table).into())
    }

    /// The rows with these columns alone.
    // unproved(pending #5244)
    pub(super) fn project(&mut self, chosen: Vec<String>, closes: bool, table: Table) -> Table {
        let table = pinned(table, |read| {
            !read.starts_with('$') && !chosen.iter().any(|n| own(n) == read)
        });
        let mut columns = Columns::new();
        let mut set = Vec::new();
        let mut keep = Vec::new();
        for name in chosen {
            if !table.may_have(&name) || columns.contains_key(&name) {
                continue;
            }
            columns.insert(&name, table.column(&name));
            let own_time = name == "_time" && table.clock == Clock::Own;
            if own_time && !closes {
                columns.remove(&name);
                continue;
            }
            if own_time || name == "_indextime" && !table.columns.contains_key(&name) {
                set.push((name.clone(), table.read(&name)));
            } else {
                keep.push(own(&name));
            }
        }
        let mut kept = keep.clone();
        kept.extend(self.of_the_module(&table));
        let after = table.plan.project(set, kept);
        let mut after = Table::of(after, columns, table.order);
        if !closes && table.clock == Clock::Own {
            after.clock = Clock::Own;
        }
        after
    }

    /// The module's own columns that a projection must leave, since a later
    /// stage goes by them.
    // unproved(pending #5244)
    fn of_the_module(&self, table: &Table) -> Vec<String> {
        let mut own = Vec::new();
        if table.clock == Clock::Own {
            own.push("$time".to_owned());
        }
        if let Running::By(keys) = &table.order {
            for (term, _) in keys {
                fields_of(term.draft(), &mut own);
            }
        }
        own.sort();
        own.dedup();
        own
    }

    // unproved(pending #5244)
    fn rename(&mut self, of: &Stage, table: Table) -> Result<Table, Table> {
        let Does::Rename(Some(pairs)) = &of.does else {
            return Err(table);
        };
        let mut all: Vec<(String, String)> = Vec::new();
        for (old, new) in pairs.iter().cloned() {
            let stars = |of: &str| of.matches('*').count();
            if stars(&old) == 0 && stars(&new) == 0 {
                all.push((old, new));
            } else if table.closed && stars(&old) == 1 && stars(&new) == 1 && all.is_empty() {
                let (before, after) = old.split_once('*').unwrap_or_default();
                all.extend(table.columns.names().iter().filter_map(|name| {
                    let inner = name.strip_prefix(before)?.strip_suffix(after)?;
                    Some((name.clone(), new.replacen('*', inner, 1)))
                }));
            } else {
                return Err(table);
            }
        }
        all.retain(|(old, new)| old != new);
        let Some(all) = renamed(all, &table) else {
            return Err(table);
        };
        if all.is_empty() {
            // No column has the name: nothing is renamed.
            return Ok(table.with(|plan| plan.map(Vec::new())));
        }
        let mut table = table;
        for (old, new) in all {
            let column = table.column(&old);
            let read = table.read(&old);
            table = moved(table, &old, &new, read, column);
        }
        Ok(table.with(|plan| plan.at(of.at.span, &of.at.via)))
    }

    // unproved(pending #5244)
    fn regex(&mut self, of: &Stage, table: Table) -> Result<Table, Table> {
        let Does::Regex(Some(part)) = &of.does else {
            return Err(table);
        };
        let (field, not, pattern) = match part {
            Tested::Text(written) => ("_raw".to_owned(), false, written.as_str()),
            Tested::Compared(written) => {
                let Some((name, rest)) = written.split_once('=') else {
                    return Err(table);
                };
                // Splunk splits at the first `=` even inside the name's quotes, and no row
                // passes: not modelled.
                if name.matches('"').count() % 2 == 1 {
                    return Err(table);
                }
                let not = name.ends_with('!');
                let name = name.trim_end_matches('!').trim();
                let name = quoted(name).map_or(name, |(inside, _)| inside);
                (name.to_owned(), not, rest.trim())
            }
        };
        let Some((pattern, _)) = quoted(pattern) else {
            return Err(table);
        };
        let of = self.field(&field, &table).plain();
        let test = matches(of, &unescaped(pattern));
        let test = if not {
            // A row without the field stays.
            test.negated().with("missing", true)
        } else {
            test
        };
        Ok(table.with(|plan| plan.filter(test)))
    }

    // unproved(pending #5244)
    fn rex(&mut self, of: &Stage, table: Table) -> Result<Table, Table> {
        let option = |name: &str| option(of, name);
        let field = option("field").unwrap_or("_raw").to_owned();
        let Does::Rex(Some(inside)) = &of.does else {
            return Err(table);
        };
        let read = self.field(&field, &table).plain();
        if let Some(mode) = option("mode") {
            if mode != "sed" || option("max_match").is_some() {
                return Err(table);
            }
            // Splunk reads its backslashes before `sed` does.
            let Some((regex, new, first)) = sed(&unescaped(inside)) else {
                return Err(table);
            };
            if !first && !goes_on(&regex, &new) {
                return Err(table);
            }
            let column = Column {
                kind: Kind::Text,
                ..table.column(&field)
            };
            let term = if column.list {
                let one = swapped(Term::element("it"), &regex, &new, first);
                unless_empty(
                    Term::call("list_map", vec![read])
                        .with("as", "it")
                        .with("do", one),
                )
            } else {
                swapped(read, &regex, &new, first)
            };
            return Ok(put(table, &field, term, column));
        }
        let Some(all) = option("max_match").map_or(Some(false), |v| match v {
            "1" => Some(false),
            "0" => Some(true),
            _ => None,
        }) else {
            return Err(table);
        };
        let regex = unescaped(inside);
        let names = named_groups(&regex);
        if names.is_empty() || names.contains(&field) {
            return Err(table);
        }
        let (pattern, case) = super::expression::pattern(&regex);
        let capture = |name: &str| {
            Term::call("capture", vec![read.again()])
                .with("pattern", pattern)
                .with("dialect", Dialect::Pcre)
                .with("case", case)
                .with("group", name)
                .with("lists", "each")
        };
        let table = pinned(table, |read| names.iter().any(|name| own(name) == read));
        // An event has one `_raw`, until a stage sets it.
        let one_raw = field == "_raw" && !table.columns.contains_key(&field);
        let lists = table.column(&field).list && !one_raw;
        let mut set = Vec::new();
        for name in &names {
            let first = capture(name);
            let found = if all {
                capture(name).with("all", true)
            } else {
                first.again()
            };
            if !table.may_have(name) {
                set.push((own(name), if lists { unless_empty(found) } else { found }));
                continue;
            }
            let old = self.field(name, &table).plain();
            if !all && !lists {
                set.push((own(name), Term::call("coalesce", vec![found, old])));
                continue;
            }
            // The first match writes over what a field has already, and the matches after it add
            // to it. Those in a field of several values all add to it (measured).
            let mut over = vec![Predicate::present(first)];
            if lists {
                let several = Term::call("size", vec![read.again()]);
                over.push(is(several, Op::Gt, whole(1)).negated());
            }
            let joined = Term::call("list_concat", vec![old.again(), found.again()]);
            let some = Predicate::present(found.again());
            let made = Term::choose(
                vec![(Predicate::all(over), found), (some, joined)],
                Some(old),
            );
            set.push((own(name), made));
        }
        let mut table = table.with(|plan| plan.map(set));
        for name in &names {
            table.set(name, Column::TEXT);
        }
        Ok(table)
    }

    // unproved(pending #5244)
    fn fillnull(&mut self, of: &Stage, table: Table) -> Result<Table, Table> {
        let with = option(of, "value").unwrap_or("0").to_owned();
        let Does::Fill(Some(names)) = &of.does else {
            return Err(table);
        };
        let mut names = names.clone();
        let every = names.is_empty() && table.closed;
        if every {
            names = table.columns.names().to_vec();
        }
        if names.is_empty() || names.iter().any(|n| n.is_empty() || n.contains('*')) {
            return Err(table);
        }
        // A field named twice is filled once.
        let mut seen = std::collections::BTreeSet::new();
        names.retain(|name| seen.insert(name.clone()));
        let mut table = table;
        let mut set = Vec::new();
        for name in &names {
            let of = self.field(name, &table).plain();
            let mut filled = Term::text(&with);
            if every {
                // A column that no row has a value in is none to Splunk, and is not filled.
                let mut why = self.session.profile.unknown("fillnull");
                why.id = format!("{}:{name}", why.id);
                filled = Term::open(&why, Term::constant(Constant::Missing), filled);
            }
            set.push((own(name), Term::call("coalesce", vec![of, filled])));
        }
        for name in &names {
            let column = Column {
                kind: Kind::Text,
                ..table.column(name)
            };
            table.set(name, column);
        }
        Ok(table.with(|plan| plan.map(set)))
    }

    // unproved(pending #5244)
    fn head(&mut self, head: bool, of: &Stage, table: Table) -> Result<Table, Table> {
        let Does::Head(cut) = &of.does else {
            return Err(table);
        };
        let Cut {
            other,
            parts,
            number,
        } = cut;
        // `head (x>1)` reads up to the first row that is not so.
        if *other {
            return Err(table);
        }
        // Splunk refuses a number beside `limit`.
        let stated = option(of, "limit");
        if number.is_some() && stated.is_some() {
            return Err(table);
        }
        let number = number.as_deref().or(stated);
        let limit = match number.map(str::parse::<u32>) {
            None if *parts => return Err(table),
            None => Limit::by(Who::Default, 10),
            Some(Ok(n)) => Limit::stated(n),
            Some(Err(_)) => return Err(table),
        };
        let profile = self.session.profile;
        if head {
            let order = table.running(profile);
            return Ok(table.with(|plan| plan.keep(limit, Keys::None, order)));
        }
        let order = table.backwards(profile);
        let mut table = table.with(|plan| plan.keep(limit, Keys::None, order));
        if let Running::By(keys) = &mut table.order {
            for (_, down) in keys {
                *down = !*down;
            }
        }
        Ok(table)
    }

    /// The keys of a sort. A text is a number or an address where it reads as
    /// one; `""` comes before numbers, those before addresses and those before
    /// other texts.
    // unproved(pending #5244)
    fn sort_keys(
        &self,
        items: &[Option<SortKey>],
        turned: bool,
        table: &Table,
    ) -> Option<Vec<(Term, bool)>> {
        let mut keys = Vec::new();
        let mut all_down = false;
        for item in items {
            let item = item.as_ref()?;
            // `- a b` is descending by both, and `-a b` by the first alone.
            let down = match item.sign {
                Some(true) => {
                    all_down = item.apart;
                    true
                }
                Some(false) => {
                    all_down = false;
                    false
                }
                None => all_down,
            };
            let down = down != turned;
            let how = item.how.as_deref().unwrap_or("auto");
            let name = item.name.as_str();
            let of = self.field(name, table);
            let cast = |to: &str| Term::call("cast", vec![of.plain()]).with("to", to);
            match (how, of.kind) {
                (_, Kind::Time) => keys.push((of.term, down)),
                ("auto" | "num", Kind::Num) => keys.push((of.term, down)),
                ("num", _) => keys.push((cast("real"), down)),
                ("str", _) => keys.push((of.plain(), down)),
                ("ip", _) => keys.push((cast("ip"), down)),
                ("auto", _) => {
                    let read = of.plain();
                    keys.extend(natural(&read).map(|key| (key, down)));
                }
                _ => return None,
            }
        }
        (!keys.is_empty()).then_some(keys)
    }

    // unproved(pending #5244)
    fn sort(&mut self, of: &Stage, table: Table) -> Result<Made, Table> {
        let Does::Sort(sort) = &of.does else {
            return Err(table);
        };
        // `limit` wins over a number that stands by itself, wherever they are.
        let number = match of.options.as_slice() {
            [] => sort.number.as_deref(),
            [one] if one.name == "limit" => Some(one.value.as_str()),
            _ => return Err(table),
        };
        let limit = match number.map(str::parse::<u32>) {
            None => Some(Limit::by(Who::Default, MOST_SORTED)),
            Some(Ok(0)) => None,
            Some(Ok(n)) => Some(Limit::stated(n)),
            Some(Err(_)) => return Err(table),
        };
        let Some(keys) = self.sort_keys(&sort.keys, sort.turned, &table) else {
            return Err(table);
        };
        let table = Table {
            order: Running::By(keys),
            ..table
        };
        match limit {
            Some(limit) => {
                let order = table.running(self.session.profile);
                Ok(table
                    .with(|plan| plan.keep(limit, Keys::None, order))
                    .into())
            }
            None => Ok(Made {
                table,
                left_out: Some("an order is written in the stage that reads it"),
            }),
        }
    }

    // unproved(pending #5244)
    fn dedup(&mut self, of: &Stage, table: Table) -> Result<Table, Table> {
        let Does::Dedup(dedup) = &of.does else {
            return Err(table);
        };
        if dedup.other {
            return Err(table);
        }
        let (names, items) = (&dedup.names, &dedup.keys);
        let mut empty = MissingKey::Drop;
        for option in &of.options {
            match (option.name.as_str(), flag(&option.value)) {
                ("keepempty", Some(true)) => empty = MissingKey::Alone,
                (_, Some(false)) => {}
                _ => return Err(table),
            }
        }
        let n = match dedup.number.as_deref().map(str::parse::<u32>) {
            None => Limit::by(Who::Default, 1),
            Some(Ok(n @ 1..)) => Limit::stated(n),
            Some(_) => return Err(table),
        };
        if names.is_empty() {
            return Err(table);
        }
        let mut table = table;
        let keys = names.iter().map(|n| self.field(n, &table).term).collect();
        let order = table.running(self.session.profile);
        if !items.is_empty() {
            // `sortby` orders what is left, and the first of each stays as it
            // came.
            let Some(by) = self.sort_keys(items, false, &table) else {
                return Err(table);
            };
            table.order = Running::By(by);
        }
        let order = if items.is_empty() {
            order
        } else {
            table.running(self.session.profile)
        };
        Ok(table.with(|plan| plan.keep(n, Keys::by(keys, empty), order)))
    }

    // unproved(pending #5244)
    fn mvexpand(&mut self, name: &str, at: &At, table: Table) -> Table {
        let field = own(name);
        let read = table.read(name);
        let known = table.columns.contains_key(name) && table.closed;
        let mut table = pinned(table, |read| read == field);
        if name == "_time" && table.clock == Clock::Own {
            table.plan = table.plan.map(vec![(field.clone(), read)]);
        }
        let index = self.fresh("$index").replace("::", "");
        let kind = table.column(name).kind;
        table.set(name, Column::one(kind));
        // A row without the field stays, with an empty text where other rows
        // have one.
        let empty = if known {
            Term::text("")
        } else {
            Term::open(
                &self.session.profile.unknown("mvexpand"),
                Term::constant(Constant::Missing),
                Term::text(""),
            )
        };
        let filled = Term::call("coalesce", vec![Term::field(&field, None), empty]);
        if let Running::By(keys) = &mut table.order {
            keys.push((Term::field(&index, None), false));
        }
        self.note(
            "megabytes of an mvexpand",
            500,
            "An mvexpand that needs more memory is cut short (limits.conf, max_mem_usage_mb).",
        );
        let (span, via) = (at.span, &at.via);
        table.with(|plan| {
            plan.expand(
                vec![(field.clone(), field.clone())],
                DropKeep::Keep,
                DropKeep::Drop,
                Maps::One,
            )
            .with("index", index.as_str())
            .at(span, via)
            .map(vec![(field, filled)])
            .at(span, via)
        })
    }

    // unproved(pending #5244)
    fn with_subsearch(&mut self, of: &Stage, table: Table) -> Result<Table, Table> {
        match &of.does {
            Does::Append(Some(pipeline)) => {
                let inner = self.pipeline(pipeline);
                self.slow();
                let order = inner.running(self.session.profile);
                let most = Limit::by(Who::Default, MOST_OF_A_JOIN);
                let inner = inner.with(|plan| plan.keep(most, Keys::None, order));
                Ok(union(vec![table, inner]))
            }
            Does::Join(Some(pipeline), names) => self.join(of, pipeline, names, table),
            _ => Err(table),
        }
    }

    // unproved(pending #5244)
    fn join(
        &mut self,
        of: &Stage,
        pipeline: &Pipeline,
        names: &[String],
        table: Table,
    ) -> Result<Table, Table> {
        let mut kind = JoinKind::Inner;
        let mut max = Some(Limit::by(Who::Default, 1));
        let mut right_wins = true;
        for option in &of.options {
            match (option.name.as_str(), option.value.as_str()) {
                ("type", "inner") => {}
                ("type", "left" | "outer") => kind = JoinKind::Left,
                ("max", "0") => max = None,
                ("max", n) => match n.parse::<u32>() {
                    Ok(n) => max = Some(Limit::stated(n)),
                    Err(_) => return Err(table),
                },
                ("overwrite", _) => match flag(&option.value) {
                    Some(wins) => right_wins = wins,
                    None => return Err(table),
                },
                _ => return Err(table),
            }
        }
        if names.is_empty() || names.iter().any(|n| n.contains('*')) {
            // Every field that both have.
            return Err(table);
        }
        let inner = self.pipeline(pipeline);
        self.slow();
        let order = || inner.running(self.session.profile);
        let key = |table: &Table, name: &String| {
            // A missing key is equal to a missing one, and to an empty one.
            let of = self.field(name, table);
            let text = if of.kind == Kind::Text {
                of.plain()
            } else {
                Term::call("cast", vec![of.plain()]).with("to", "string")
            };
            Term::call("coalesce", vec![text, Term::text("")])
        };
        let right_keys = || names.iter().map(|n| key(&inner, n)).collect::<Vec<_>>();
        let on = names
            .iter()
            .map(|n| (key(&table, n), key(&inner, n)))
            .collect();
        let most = Limit::by(Who::Default, MOST_OF_A_JOIN);
        let mut right = inner.plan.again().keep(most, Keys::None, order());
        if let Some(max) = max {
            right = right.keep(max, Keys::by(right_keys(), MissingKey::Same), order());
        }
        // What starts with `_` is Splunk's own, and stays the left row's.
        let mut left_out: Vec<String> = ["$time", "$arrived", "_time", "_indextime", "_raw"]
            .map(str::to_owned)
            .into();
        let internal = inner.columns.names().iter().filter(|n| n.starts_with('_'));
        left_out.extend(internal.cloned());
        left_out.sort();
        left_out.dedup();
        let right = right.without(left_out);
        let clash = if right_wins {
            Clash::Right
        } else {
            Clash::Left
        };
        let mut columns = table.columns.again();
        for name in inner.columns.names().iter().filter(|n| !n.starts_with('_')) {
            let column = inner.column(name);
            let both = columns.get(name);
            let same = both.is_none_or(|b| b.kind == column.kind) && table.closed;
            columns.insert(
                name,
                if same {
                    Column {
                        kind: column.kind,
                        list: column.list || both.is_some_and(|b| b.list),
                        evaluated: false,
                    }
                } else {
                    Column::TEXT
                },
            );
        }
        let plan = Plan::join(kind, table.plan, right, Keys::by(on, MissingKey::Same)).clash(clash);
        Ok(Table {
            plan,
            columns,
            closed: table.closed && inner.closed,
            clock: table.clock,
            arrival: table.arrival,
            order: Running::Unknown,
        })
    }

    // unproved(pending #5244)
    fn lookup(&mut self, of: &Stage, table: Table) -> Result<Table, Table> {
        let Does::Lookup(Some(lookup)) = &of.does else {
            return Err(table);
        };
        let (keys, outputs, only_new) = (&lookup.keys, &lookup.outputs, lookup.only_new);
        let name = lookup.name.as_ref();
        let Some(name) = name.filter(|name| fits(name, keys, outputs)) else {
            return Err(table);
        };
        let mut read: Vec<String> = keys.iter().chain(outputs).map(|(c, _)| own(c)).collect();
        read.sort();
        read.dedup();
        let file = name.to_lowercase().ends_with(".csv");
        let unknown = self.session.profile.unknown("lookup");
        let mut params = Vec::new();
        let mut tests = Vec::new();
        for (i, (column, field)) in keys.iter().enumerate() {
            let param = format!("k{i}");
            let of = Term::param(&param);
            let same = is(of, Op::Eq(None), Term::field(&own(column), None)).converted(As::Str);
            tests.push(if file {
                same
            } else {
                // `transforms.conf` may match by wildcard, network or without
                // letter case, and may give a value where nothing matches.
                Predicate::from_json(crate::form::Value::json(Term::any(&unknown)))
            });
            params.push((param, self.field(field, &table).plain()));
        }
        let test = if tests.len() == 1 {
            tests.remove(0)
        } else {
            Predicate::all(tests)
        };
        let hidden = |i: usize| format!("$l{i}");
        let aggs = outputs
            .iter()
            .enumerate()
            .map(|(i, (column, _))| {
                Aggregate::new(&hidden(i), Agg::List(Term::field(&own(column), None)))
                    .with("elements", "each")
                    .with("order", super::search::any_order())
                    .with("empty", "missing")
            })
            .collect();
        let rows = Plan::reference(name, read)
            .filter(test)
            .group(Keys::None, aggs, OnEmpty::Row);
        let there = Predicate::all(
            keys.iter()
                .map(|(_, field)| Predicate::present(self.field(field, &table).plain()))
                .collect(),
        );
        let mut set = Vec::new();
        for (i, (_, field)) in outputs.iter().enumerate() {
            let found = Term::field(&hidden(i), None);
            let old = table
                .may_have(field)
                .then(|| self.field(field, &table).plain());
            let term = match (old, only_new) {
                (None, _) => found,
                (Some(old), true) => Term::call("coalesce", vec![old, found]),
                // Without a match the field is taken away; without a key the
                // row is left as it is.
                (Some(old), false) => Term::choose(vec![(there.again(), found)], Some(old)),
            };
            set.push((own(field), term));
        }
        let gone = (0..outputs.len()).map(hidden).collect::<Vec<_>>();
        let mut table = table.with(|plan| {
            plan.apply(params, rows, true).map(set).with(
                "drop",
                crate::form::list(gone.iter().map(|n| crate::form::text(n)).collect()),
            )
        });
        for (_, field) in outputs {
            table.set(field, Column::TEXT);
        }
        Ok(table)
    }

    // unproved(pending #5244)
    fn inputlookup(&mut self, of: &Stage, table: Table) -> Result<Table, Table> {
        let Does::Inputlookup(Some(lookup)) = &of.does else {
            return Err(table);
        };
        // The table's columns are those the search names from here on: what
        // reads the others is a stage that names them.
        let columns: std::collections::BTreeSet<String> = lookup
            .columns
            .iter()
            .map(|name| own(name))
            .filter(|column| !column.is_empty())
            .collect();
        let plan = Plan::reference(&lookup.name, columns.into_iter().collect());
        let table = Table {
            order: Running::Unknown,
            ..Table::unknown(plan)
        };
        Ok(self.kept(table, lookup.terms.as_ref()))
    }

    // unproved(pending #5244)
    fn convert(&mut self, of: &Stage, table: Table) -> Result<Table, Table> {
        let format = option(of, "timeformat").unwrap_or("%m/%d/%Y %H:%M:%S");
        let Some(format) = super::expression::format_of(format) else {
            return Err(table);
        };
        let Does::Convert(words) = &of.does else {
            return Err(table);
        };
        let mut parts = words.iter().peekable();
        let mut set = Vec::new();
        while let Some(call) = parts.next() {
            let WordKind::Call(Some((how, field))) = &call.kind else {
                return Err(table);
            };
            let field = field.clone();
            let mut into = field.clone();
            if parts.peek().is_some_and(|p| says(p, "as")) {
                parts.next();
                match parts.next() {
                    // A macro may be any name.
                    Some(name) if !matches!(name.kind, WordKind::Other) => {
                        into.clone_from(&name.name);
                    }
                    _ => return Err(table),
                }
            }
            if field.contains('*') {
                return Err(table);
            }
            let read = self.field(&field, &table);
            let made = match how.as_str() {
                "ctime" => {
                    let at = timed(read);
                    let call = Term::call("format_time", vec![at]).with("format", format.as_str());
                    (self.zoned(call), Kind::Str)
                }
                "num" => (super::table::number(read.plain()), Kind::Num),
                _ => return Err(table),
            };
            set.push((into, made));
        }
        if set.is_empty() {
            return Err(table);
        }
        let mut table = table;
        let mut terms = Vec::new();
        for (name, (term, kind)) in set {
            table.set(&name, Column::one(kind));
            terms.push((own(&name), term));
        }
        Ok(table.with(|plan| plan.map(terms)))
    }
}

/// An option's value, where a stage has it.
// unproved(pending #5244)
fn option<'a>(of: &'a Stage, name: &str) -> Option<&'a str> {
    let found = of.options.iter().find(|o: &&Opt| o.name == name);
    found.map(|o| o.value.as_str())
}

/// Whether a word is this one, in any letter case.
// unproved(pending #5244)
pub(super) fn says(of: &Word, word: &str) -> bool {
    of.text.to_lowercase() == word
}

/// The rows of several tables.
// unproved(pending #5244)
fn union(tables: Vec<Table>) -> Table {
    let mut columns = Columns::new();
    let closed = tables.iter().all(|t| t.closed);
    let clocks: Vec<Clock> = tables.iter().map(|t| t.clock).collect();
    // Rows with the event's own time beside rows with a column of that name have
    // the column alone.
    let own_time = clocks.iter().all(|c| *c == Clock::Own);
    // So with the time of indexing, beside rows that lost it or have a column of that name.
    let arrival = tables
        .iter()
        .all(|t| t.is_arrival("_indextime") || t.closed && !t.columns.contains_key("_indextime"));
    let mut plans = Vec::new();
    let mut times = Vec::new();
    for mut table in tables {
        if !own_time && table.clock == Clock::Own {
            let time = table.read("_time");
            table = put(table, "_time", time, Column::one(Kind::Time));
        }
        if !arrival && table.is_arrival("_indextime") {
            let time = table.read("_indextime");
            table = put(table, "_indextime", time, Column::one(Kind::Time));
        }
        if table.clock == Clock::Column {
            times.push(table.column("_time").kind);
        }
        for name in table.columns.names() {
            let Some(column) = table.columns.get(name) else {
                continue;
            };
            let both = columns.get(name);
            let made = match both {
                Some(both) if both.kind != column.kind => Column::TEXT,
                Some(both) => Column {
                    list: both.list || column.list,
                    evaluated: both.evaluated && column.evaluated,
                    ..column
                },
                None if closed => column,
                None => Column::TEXT,
            };
            columns.insert(name, made);
        }
        plans.push(table.plan);
    }
    let clock = if own_time {
        Clock::Own
    } else if clocks.iter().all(|c| *c == Clock::Gone) {
        Clock::Gone
    } else {
        Clock::Column
    };
    if clock == Clock::Column {
        let time = times.first().copied();
        let same = time.filter(|t| times.iter().all(|other| other == t));
        columns.insert("_time", Column::one(same.unwrap_or(Kind::Text)));
    }
    Table {
        plan: Plan::union(plans),
        columns,
        closed,
        clock,
        arrival,
        order: Running::Unknown,
    }
}

/// The keys Splunk's `sort` compares a text by: the number it starts with, or
/// else the text. What starts with no number stands before or after the digits.
// unproved(pending #5244)
fn natural(of: &Term) -> [Term; 4] {
    let found = Term::call("capture", vec![of.again()])
        .with(
            "pattern",
            r"^\s*([+-]?(?:\d+\.?\d*|\.\d+)(?:[eE][+-]?\d+)?)",
        )
        .with("dialect", Dialect::Pcre)
        .with("case", Case::Exact)
        .with("group", 1);
    let number = number(found);
    let before = is(of.again(), Op::Lt, Term::text("0")).with("case", Case::Exact);
    let place = Term::choose(
        vec![
            (
                Predicate::not(Predicate::present(of.again())),
                Term::constant(Constant::Missing),
            ),
            (Predicate::present(number.again()), whole(1)),
            (before, whole(0)),
        ],
        Some(whole(2)),
    );
    let address = Term::call("cast", vec![of.again()]).with("to", "ip");
    [place, number, address, of.again()]
}

/// Rows that stay where they are when the columns for which `lost` holds change: their keys
/// become columns of the module's own.
// unproved(pending #5244)
fn pinned(table: Table, lost: impl Fn(&str) -> bool) -> Table {
    let mut reads = Vec::new();
    if let Running::By(keys) = &table.order {
        for (term, _) in keys {
            fields_of(term.draft(), &mut reads);
        }
    }
    reads.retain(|read| lost(read));
    super::pins::pinned(table, &reads)
}

// unproved(pending #5244)
fn moved(table: Table, old: &str, new: &str, read: Term, column: Column) -> Table {
    let mut table = pinned(table, |read| read == own(old) || read == own(new));
    let known = table.may_have(old);
    table.unset(old);
    if known {
        table.set(new, column);
    } else {
        table.unset(new);
    }
    let set = vec![(own(new), read)];
    let drop = crate::form::list(vec![crate::form::text(&own(old))]);
    table.with(|plan| plan.map(set).with("drop", drop))
}

/// The pairs of a `rename`, each of which works on what those before it left. None where Splunk's
/// answer is not known.
///
/// Of two pairs with one old name the last counts. The rest keep the order they are written in,
/// unless a pair writes a name that an earlier one moves. Then the names decide (measured, for every
/// two pairs over four names): `b as c, a as b` works as `a as b, b as c` does, since `a` is less than
/// `b`, and `a as b, c as a` works as written. The first holds only where some row of the results has
/// a value in each of `a` and `b`, and a search does not say so: the answer is not known. No such rule
/// holds for more pairs that meet this way.
// unproved(pending #5244)
fn renamed(pairs: Vec<(String, String)>, table: &Table) -> Option<Vec<(String, String)>> {
    let mut all: Vec<(String, String)> = Vec::new();
    for (old, new) in pairs {
        all.retain(|(before, _)| *before != old);
        all.push((old, new));
    }
    let mut rest = all.as_slice();
    while let Some(((x, t), after)) = rest.split_first() {
        rest = after;
        let Some((y, _)) = after.iter().find(|(_, new)| new == x) else {
            continue;
        };
        // Whether a third pair shares a name with the two.
        let names = [x, y, t];
        let shares = |(old, new): &&(String, String)| names.contains(&old) || names.contains(&new);
        let more = all.iter().filter(shares).count() > 2;
        let as_written = t == y || x < y || !table.may_have(x) || !table.may_have(y);
        if more || !as_written {
            return None;
        }
    }
    Some(all)
}

/// The columns a term reads.
// unproved(pending #5244)
pub(super) fn fields_of(of: &Json, into: &mut Vec<String>) {
    use opentide_mir::Kind as Is;
    match &of.kind {
        Is::List(items) => items.iter().for_each(|i| fields_of(i, into)),
        Is::Object(members) => {
            for (name, value) in members {
                match (&value.kind, name.as_str()) {
                    (Is::Str(field), "field") => into.push(field.clone()),
                    _ => fields_of(value, into),
                }
            }
        }
        _ => {}
    }
}

/// `s/a/b/g`: what is replaced, with what, and whether only once.
// unproved(pending #5244)
fn sed(of: &str) -> Option<(String, String, bool)> {
    let rest = of.strip_prefix('s')?;
    let by = rest.chars().next().filter(|c| !c.is_alphanumeric())?;
    let mut parts = vec![String::new()];
    let mut chars = rest.get(by.len_utf8()..)?.chars();
    while let Some(c) = chars.next() {
        let last = parts.last_mut()?;
        if c == '\\' {
            let next = chars.next()?;
            if next != by {
                last.push('\\');
            }
            last.push(next);
        } else if c == by {
            parts.push(String::new());
        } else {
            last.push(c);
        }
    }
    let [regex, new, flags] = parts.as_slice() else {
        return None;
    };
    let first = match flags.trim() {
        "" => true,
        "g" => false,
        _ => return None,
    };
    let new = groups(&new.replace("\\\\", "\u{0}")).replace('\u{0}', "\\");
    // `&` is the whole match in some seds, and was not asked of this one.
    (!new.contains('&')).then(|| (regex.clone(), new, first))
}

/// Whether `s/…/…/g` changes what every engine changes. Splunk cuts the text after each match and
/// starts again on the rest, so what looks back finds nothing there, and after a match of nothing it
/// goes on one character later, where others first ask for a longer match at the same place
/// (measured: `s/\\b\\d/N/g` of `12` is `NN`, and `s/x*/-/g` of `abc` is `-a-b-c`).
// unproved(pending #5244)
pub(in crate::spl) fn goes_on(regex: &str, new: &str) -> bool {
    use regex_syntax::hir::Look;
    // `\A` holds at the start of each rest, and `^` only at the start of the text.
    if regex.contains("\\A") || regex.len() > LONG || !simple_classes(regex) {
        return false;
    }
    // What looks ahead is not read there: it is written as what may be nothing. `\<` is the edge of
    // a word there.
    let written = regex.replace("(?=", "(?:|").replace("(?!", "(?:|");
    let written = written.replace("\\<", "<").replace("\\>", ">");
    let Ok(of) = regex_syntax::parse(&written) else {
        return false;
    };
    let says = of.properties();
    if says
        .look_set()
        .iter()
        .any(|look| !matches!(look, Look::Start | Look::End))
    {
        return false;
    }
    let once = says.look_set_prefix().contains(Look::Start);
    takes_some(&of) || ((once || new.is_empty()) && nothing_last(&of))
}

/// How long a pattern of `sed` is read.
const LONG: usize = 2000;

/// Whether every match has a character. A part that never matches is not said to.
// unproved(pending #5244)
fn takes_some(of: &regex_syntax::hir::Hir) -> bool {
    of.properties().minimum_len().is_some_and(|least| least > 0)
}

/// Whether the classes of a pattern are read as PCRE reads them, which has no class in a class and no
/// `&&`, `--` or `~~`.
// unproved(pending #5244)
fn simple_classes(regex: &str) -> bool {
    let mut inside = false;
    let mut rest = regex.chars().peekable();
    while let Some(c) = rest.next() {
        match (c, rest.peek().copied()) {
            ('\\', _) => {
                rest.next();
            }
            ('[', Some(':')) if inside => {
                // `[:space:]`
                while rest.next().is_some_and(|c| c != ']') {}
            }
            ('[', _) if inside => return false,
            ('&' | '-' | '~', Some(next)) if inside && next == c => return false,
            ('[', _) => inside = true,
            (']', _) => inside = false,
            _ => {}
        }
    }
    true
}

/// Whether a pattern matches nothing at a place only where it matches nothing longer there.
// unproved(pending #5244)
fn nothing_last(of: &regex_syntax::hir::Hir) -> bool {
    use regex_syntax::hir::HirKind;
    match of.kind() {
        HirKind::Empty | HirKind::Literal(_) | HirKind::Class(_) | HirKind::Look(_) => true,
        HirKind::Repetition(of) => of.greedy && nothing_last(&of.sub),
        HirKind::Capture(of) => nothing_last(&of.sub),
        HirKind::Concat(all) => all.iter().all(nothing_last),
        HirKind::Alternation(all) => {
            let before = all.split_last().map_or(&[][..], |(_, before)| before);
            before.iter().all(takes_some) && all.iter().all(nothing_last)
        }
    }
}

/// The names of a pattern's groups.
// unproved(pending #5244)
fn named_groups(of: &str) -> Vec<String> {
    let mut names: Vec<String> = Vec::new();
    let mut rest = of;
    while let Some(at) = rest.find("(?") {
        let after = rest.get(at + 2..).unwrap_or_default();
        let after = after.strip_prefix('P').unwrap_or(after);
        if let Some(name) = after.strip_prefix('<').and_then(|a| a.split('>').next())
            && !name.starts_with(['=', '!'])
            && !name.is_empty()
            && name.chars().all(|c| c.is_ascii_alphanumeric() || c == '_')
            && !names.iter().any(|n| n == name)
        {
            names.push(name.to_owned());
        }
        rest = rest.get(at + 2..).unwrap_or_default();
    }
    names
}
