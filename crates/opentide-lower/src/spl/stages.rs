//! The commands.

use super::assigned::all_whole;
#[cfg(verus_keep_ghost)]
use super::assigned::{
    evaluated, lemma_eval, lemma_evaluated_eased, lemma_evaluated_more, lemma_evaluated_none,
};
use super::columns::Columns;
use super::expression::{groups, is, macro_box, swapped, timed, unless_empty};
#[cfg(verus_keep_ghost)]
use super::flows::cols_of;
use super::pins::put;
use super::plain::{At, Cut, Does, Opt, Pipeline, Search, Stage, Word, WordKind};
use super::read::{flag, unescaped};
#[cfg(verus_keep_ghost)]
use super::staged::{lemma_where, stage_said, told_stage};
use super::table::{Clock, Column, Kind, Running, Table, number, own, whole};
use super::{Lowering, Made, plan};
use crate::form::{
    Agg, Aggregate, Argument, Constant, From as Who, Json, Keys, Limit, Op, Plan, Predicate, Term,
};
use crate::profile::Lowers;
use crate::words::{
    BoxRows, Case, Clash, Dialect, DropKeep, JoinKind, Maps, MissingKey, OnEmpty, Truth,
};
use vstd::prelude::*;

/// `limits.conf`, `[subsearch] maxout`.
pub(super) const MOST_OF_A_SUBSEARCH: u32 = 10_000;
/// `limits.conf`, `[join] subsearch_maxout`, and `append`'s `maxout`.
const MOST_OF_A_JOIN: u32 = 50_000;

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
            Does::Search(Some(search)) if !first => {
                Ok(super::searched::searched(self, search, table))
            }
            Does::Where(_) => self.where_stage(of, table),
            Does::Eval(_) => self.eval_stage(of, table),
            Does::Columns(_) => match super::kept::kept(of, table) {
                Ok(made) => return made,
                Err(table) => Err(table),
            },
            Does::Fill(Some(names)) => super::filled::filled(of, names.as_slice(), table),
            Does::Rename(Some(pairs)) => super::renamed::renamed(self, pairs.as_slice(), table),
            Does::Regex(Some(what)) => super::regexed::regexed(self, what, table),
            Does::Rex(Some(inside)) => {
                super::extracted::extracted(self, of, inside.as_str(), table)
            }
            Does::Head(cut) => {
                match super::headed::headed(self.session.profile(), of, cut, table) {
                    Ok(table) => Ok(table),
                    Err(table) => super::turned::tailed(self.session.profile(), of, cut, table),
                }
            }
            Does::Unread => match super::turned::unread(of, table) {
                Ok(made) => return made,
                Err(table) => Err(table),
            },
            Does::Dedup(dedup) => super::deduped::deduped(self, of, dedup, table),
            Does::Makemv(makemv) => super::revalued::split_field(self, of, makemv, table),
            Does::Nomv(field) => super::revalued::one_line_field(self, of, field, table),
            Does::Convert(words) => super::converted::dated(self, of, words, table),
            Does::Sort(sort) => {
                match super::sorted::sorted(self.session.profile(), of, sort, table) {
                    Ok((table, left_out)) => {
                        return Made {
                            table,
                            left_out: if left_out {
                                Some("an order is written in the stage that reads it")
                            } else {
                                None
                            },
                        };
                    }
                    Err(table) => Err(table),
                }
            }
            Does::Counts(counts) => super::counted::counted(self, of, counts, table),
            Does::Bin(words) => super::binned::binned(self, of, words.as_slice(), table),
            Does::Inputlookup(Some(asks)) if first => super::filed::of_file(self, of, asks, table),
            Does::Lookup(Some(asks)) => super::looked::looked(self, of, asks, table),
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
                    listed: table.listed,
                };
                proof_decl! { let ghost at = placed; }
                table = Table {
                    plan: self.session.eased(placed.plan),
                    columns: placed.columns,
                    closed: placed.closed,
                    clock: placed.clock,
                    arrival: placed.arrival,
                    order: placed.order,
                    listed: placed.listed,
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
                // Every other one that is not the first is lowered by now.
                return match search {
                    Some(search) => self.events(search),
                    None if first => Table::events(plan(&["events".to_owned()]))
                        .filtered(Predicate::literal(Truth::True)),
                    None => table.filtered(Predicate::literal(Truth::True)),
                }
                .into();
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
            Some(Lowers::Code(_)) if WRITES.contains(&name) || self.options_known(name, of) => {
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
    fn events(&mut self, search: &Search) -> Table {
        let table = Table::events(plan(&["events".to_owned()]));
        self.loose = false;
        let test = search.terms.as_ref().map(|t| self.search_test(t, &table));
        let test = test.unwrap_or_else(|| Predicate::literal(Truth::True));
        let table = self.window(table, search, false);
        self.timed.clear();
        table.with(|plan| plan.filter(test))
    }

    // unproved(pending #5244)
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
            "rename" => self.rename(of, table)?,
            "rex" | "erex" => self.rex(of, table)?,
            "fillnull" => self.fillnull(of, table)?,
            "head" | "tail" => self.head(name == "head", of, table)?,
            "mvexpand" => {
                let limit = option("limit");
                let most = limit.map_or(Some(0), super::headed::count_of);
                let (Does::Mvexpand(Some(field)), Some(most)) = (&of.does, most) else {
                    return Err(table);
                };
                self.mvexpand(field, i64::from(most), &of.at, table)
            }
            // Splunk: "The 'append' command cannot be the first command in a search".
            "append" | "join" if first => return Err(table),
            "append" | "join" => self.with_subsearch(of, table)?,
            // Splunk refuses it after some stages, such as `head`, and adds its
            // rows to those before it after others, such as `eval` (measured).
            "multisearch" if !first => return Err(table),
            "multisearch" => {
                let Does::Multisearch(Some(parts)) = &of.does else {
                    return Err(table);
                };
                // "'multisearch' subsearches can contain only streaming commands".
                let may = |p: &Option<Pipeline>| p.as_ref().is_some_and(super::appended::may_weave);
                if parts.len() < 2 || !of.options.is_empty() || !parts.iter().all(may) {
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
    fn rename(&mut self, of: &Stage, table: Table) -> Result<Table, Table> {
        let Does::Rename(Some(pairs)) = &of.does else {
            return Err(table);
        };
        let table = if pairs.iter().any(|(old, _)| old.contains('*')) {
            table.all_known()
        } else {
            table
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

    /// `rex mode=sed`.
    // unproved(pending #5244): what `replace` gives is not proved (`expression/texts.rs`).
    fn rex(&mut self, of: &Stage, table: Table) -> Result<Table, Table> {
        let Does::Rex(Some(inside)) = &of.does else {
            return Err(table);
        };
        if option(of, "mode") != Some("sed") || option(of, "max_match").is_some() {
            return Err(table);
        }
        // Splunk reads its backslashes before `sed` does.
        let Some((regex, new, first)) = sed(&unescaped(inside)) else {
            return Err(table);
        };
        if !first && !goes_on(&regex, &new) {
            return Err(table);
        }
        let field = option(of, "field").unwrap_or("_raw").to_owned();
        let read = self.field(&field, &table).plain();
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
        Ok(put(table, &field, term, column))
    }

    /// `fillnull` without names: every column, where the search says which there are.
    // unproved(pending #5244): which columns it fills, and so what is known of them after it, is
    // the environment's to say.
    fn fillnull(&mut self, of: &Stage, table: Table) -> Result<Table, Table> {
        let with = option(of, "value").unwrap_or("0").to_owned();
        if !matches!(&of.does, Does::Fill(Some(names)) if names.is_empty()) {
            return Err(table);
        }
        let mut table = table.all_known();
        let names = table.columns.names().to_vec();
        if !table.closed || names.is_empty() || names.iter().any(|n| n.is_empty()) {
            return Err(table);
        }
        let mut set = Vec::new();
        for name in &names {
            // A column that no row has a value in is none to Splunk, and is not filled.
            let mut why = self.session.profile.unknown("fillnull");
            why.id = format!("{}:{name}", why.id);
            let text = Term::text(&with);
            let filled = Term::open(&why, Term::constant(Constant::Missing), text);
            let of = self.field(name, &table).plain();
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

    /// `head` and `tail` of a number that the meaning leaves open: 0, and `+5`.
    // unproved(pending #5244): the meaning says nothing of them.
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
        let table = if head {
            table
        } else {
            Table {
                order: super::turned::from_its_end(&table.order),
                ..table
            }
        };
        let order = table.running(self.session.profile);
        Ok(table.with(|plan| plan.keep(limit, Keys::None, order)))
    }

    /// A row for each value of a field, the first `most` of them where it is not 0.
    // unproved(pending #5244): its rows run by the keys before it and then by the place of the value, so
    // of two rows that tie the values may mix, which the meaning keeps apart.
    fn mvexpand(&mut self, name: &str, most: i64, at: &At, table: Table) -> Table {
        if name == "_time" && table.clock == Clock::Own || table.is_arrival(name) {
            // The event's own time is one value.
            return table.with(|plan| plan.map(Vec::new()));
        }
        let field = own(name);
        let known = table.knows(name);
        let mut table = pinned(table, |read| read == field);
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
        let place = Term::field(&index, None);
        table.with(|plan| {
            let all = plan
                .expand(
                    vec![(field.clone(), field.clone())],
                    DropKeep::Keep,
                    DropKeep::Drop,
                    Maps::One,
                )
                .with("index", index.as_str())
                .at(span, via);
            let some = if most == 0 {
                all
            } else {
                let there = Predicate::present(place.again());
                let within = is(place, Op::Lt, whole(most));
                all.filter(Predicate::some_of(vec![Predicate::not(there), within]))
                    .at(span, via)
            };
            some.map(vec![(field, filled)]).at(span, via)
        })
    }

    // unproved(pending #5244)
    fn with_subsearch(&mut self, of: &Stage, table: Table) -> Result<Table, Table> {
        match &of.does {
            Does::Append(Some(pipeline)) if of.options.is_empty() => {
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
        for (i, option) in of.options.iter().enumerate() {
            if option.joins || of.options[..i].iter().any(|o| o.name == option.name) {
                return Err(table);
            }
            let value = option.value.to_ascii_lowercase();
            match (option.name.as_str(), value.as_str()) {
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
        if !super::appended::are_keys(names) {
            // Without a name, every field that both have; Splunk refuses one that is there twice.
            return Err(table);
        }
        let (table, inner) = (table.all_known(), self.pipeline(pipeline).all_known());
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
            listed: None,
        })
    }

    // unproved(vendor): what `transforms.conf` says of a lookup by its name is unknown
    fn lookup(&mut self, of: &Stage, table: Table) -> Result<Table, Table> {
        let Does::Lookup(Some(lookup)) = &of.does else {
            return Err(table);
        };
        let (keys, outputs, only_new) = (&lookup.keys, &lookup.outputs, lookup.only_new);
        let name = lookup.name.as_ref();
        let Some(name) = name.filter(|name| fits(name, keys, outputs)) else {
            return Err(table);
        };
        if super::filed::names_file(name) {
            // What of a file is not proved is a box.
            return Err(table);
        }
        let mut read: Vec<String> = keys.iter().chain(outputs).map(|(c, _)| own(c)).collect();
        read.sort();
        read.dedup();
        let unknown = self.session.profile.unknown("lookup");
        let mut params = Vec::new();
        let mut tests = Vec::new();
        for (i, (_, field)) in keys.iter().enumerate() {
            // `transforms.conf` may match by wildcard, network or without letter case, and may
            // give a value where nothing matches.
            tests.push(Predicate::from_json(crate::form::Value::json(Term::any(
                &unknown,
            ))));
            let param = format!("k{i}");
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
        if !super::filed::is_where(lookup.terms.as_ref()) {
            // A word is no test there: `where web1` keeps every row (measured).
            return Err(table);
        }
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
                "num" => (leading_number(read), Kind::Text),
                _ => return Err(table),
            };
            let column = Column {
                kind: made.1,
                list: how == "num",
                evaluated: into == field && table.column(&field).evaluated,
            };
            set.push((into, made.0, column));
        }
        if set.is_empty() {
            return Err(table);
        }
        let mut table = table;
        let mut terms = Vec::new();
        for (name, term, column) in set {
            table.set(&name, column);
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
    let tables: Vec<Table> = if tables.iter().all(Table::is_known) {
        tables.into_iter().map(Table::all_known).collect()
    } else {
        tables
    };
    let tables = match <[Table; 2]>::try_from(tables) {
        Ok([one, other]) => match super::appended::appended(one, other) {
            Ok(both) => return both,
            Err(two) => vec![two.0, two.1],
        },
        Err(tables) => tables,
    };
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
        listed: None,
    }
}

/// The number that a text starts with, after the blanks at its start.
const NUMBER: &str = r"^[ \t]*([+-]?(?:\d+\.?\d*|\.\d+)(?:[eE][+-]?\d+)?)";

/// The part of a text that [`NUMBER`] finds, or its group.
fn numbered(of: Term, group: u32) -> Term {
    Term::call("capture", vec![of])
        .with("pattern", NUMBER)
        .with("dialect", Dialect::Pcre)
        .with("case", Case::Exact)
        .with("group", group)
}

/// `num` of `convert`: of each value the number it starts with, as it is written.
// unproved(pending #5244): it goes by a pattern.
fn leading_number(of: super::expression::Val) -> Term {
    if of.list {
        let one = numbered(Term::element("it"), 0);
        let all = Term::call("list_map", vec![of.plain()])
            .with("as", "it")
            .with("do", one);
        unless_empty(all)
    } else {
        let text = Term::call("cast", vec![of.plain()]).with("to", "string");
        numbered(text, 0)
    }
}

/// The keys Splunk's `sort` compares a text by: the number it starts with, or
/// else the text. What starts with no number stands before or after the digits, and what is an
/// address, `10.2.0.1`, goes among the numbers by the first of its four, and among addresses by all.
/// Splunk compares an address with a number by `10.2`, which puts some of them in a circle: no key
/// says that, and the whole numbers stand right here.
// unproved(pending #5244)
pub(super) fn natural(of: &Term) -> [Term; 4] {
    let number = number(numbered(of.again(), 1));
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
    let four = super::expression::matches(of.again(), r"^\d+\.\d+\.\d+\.\d+$");
    let first = Term::call("capture", vec![of.again()])
        .with("pattern", r"^(\d+)\.\d+\.\d+\.\d+$")
        .with("dialect", Dialect::Pcre)
        .with("case", Case::Exact)
        .with("group", 1);
    let number = Term::choose(vec![(four, self::number(first))], Some(number));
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
