//! The commands.

use super::assigned::all_whole;
#[cfg(verus_keep_ghost)]
use super::assigned::{
    evaluated, lemma_eval, lemma_evaluated_eased, lemma_evaluated_more, lemma_evaluated_none,
};
#[cfg(verus_keep_ghost)]
use super::boxed::{boxed_so, is_boxed, lemma_macro_stage};
use super::columns::Columns;
#[cfg(verus_keep_ghost)]
use super::expression::cut_free;
use super::expression::{groups, macro_box, swapped, timed, unless_empty};
#[cfg(verus_keep_ghost)]
use super::filed::filed_so;
#[cfg(verus_keep_ghost)]
use super::flows::{cols_of, lemma_aside_goes_on};
#[cfg(verus_keep_ghost)]
use super::flows::{flows, lemma_goes_on_itself};
#[cfg(verus_keep_ghost)]
use super::mixed_said::part_value;
use super::pins::put;
use super::plain::{Cut, Does, Opt, Pipeline, Stage, Word, WordKind};
use super::read::unescaped;
#[cfg(verus_keep_ghost)]
use super::staged::{lemma_where, stage_said, told_stage};
#[cfg(verus_keep_ghost)]
use super::started::{made_may, made_so, whole_seconds};
#[cfg(verus_keep_ghost)]
use super::stopped::{carries, has_no_element, lemma_carries_over, stops_on};
use super::table::{Clock, Column, Kind, Running, Table, own};
#[cfg(verus_keep_ghost)]
use super::tallied::{spanned_so, tallied_so};
use super::unioned::union;
use super::{Lowering, Made, plan};
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{
    Agg, Aggregate, Argument, Constant, From as Who, Json, Keys, Limit, Plan, Predicate, Term,
};
#[cfg(verus_keep_ghost)]
use crate::made::plainly;
use crate::profile::Lowers;
#[cfg(verus_keep_ghost)]
use crate::told::worth;
use crate::words::{BoxRows, OnEmpty, Truth};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Value;
use vstd::prelude::*;

/// `limits.conf`, `[subsearch] maxout`.
#[verus_verify]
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
    /// One stage over the rows before it. `read`: whether a later stage goes by the order of the
    /// rows of this one, which is said of a `chart` only.
    #[verus_spec(r =>
        ensures
            !(of.name@ == "chart"@ && read) || is_boxed(*of) ==> stage_said(*old(self), table, *final(self), r.table, *of, first),
            told_stage(cols_of(table), *of) && stops_on(*of) && !first && !(of.name@ == "chart"@ && read) && has_no_element(*old(self)) && cut_free(*final(self), *old(self))
                ==> carries(*old(self), table, *final(self), r.table),
            first ==> (of.does matches Does::Tstats(tstats) ==> tallied_so(*old(self), *final(self), r.table, *of, tstats) && spanned_so(*old(self), *final(self), r.table, *of, tstats)),
            first ==> made_so(*old(self), *final(self), r.table, *of),
            first ==> (of.does matches Does::Inputlookup(Some(asks)) ==> filed_so(*old(self), *final(self), r.table, *of, asks)),
            first ==> (is_boxed(*of) ==> boxed_so(*old(self), *final(self), r.table, *of)),
    )]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(clippy::too_many_lines, reason = "an arm for each command")
    )]
    pub(super) fn stage(&mut self, of: &Stage, table: Table, first: bool, read: bool) -> Made {
        proof! {
            reveal(super::beside_rows::told_besides);
            reveal_strlit("stats");
            reveal_strlit("eventstats");
            reveal_strlit("streamstats");
            reveal_strlit("chart");
            assert("chart"@[0] != "stats"@[0]);
        }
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
            Does::Unread
                if of.name.as_str() == "transaction" || of.name.as_str() == "timechart" =>
            {
                let from = table;
                proof_decl! { let ghost (was, before) = (*self, from); }
                let to = super::boxed::of_command(self.session.profile(), of, from, first);
                proof! {
                    lemma_goes_on_itself(was);
                    lemma_macro_stage(was, before, to, *of, first);
                }
                return Made {
                    table: to,
                    left_out: None,
                };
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
            Does::Counts(counts) => match super::counted::counted(self, of, counts, table) {
                Ok(table) => Ok(table),
                // At the start of a search a `chart` has no row, which another stage makes; one
                // whose order is read is lowered with it in `other_stage`.
                Err(table) => match if first || read {
                    Err(table)
                } else {
                    super::charted::charted(self, of, counts, table)
                } {
                    Ok(table) => Ok(table),
                    Err(table) => super::beside::beside(self, of, counts, table),
                },
            },
            Does::Bin(words) => super::binned::binned(self, of, words.as_slice(), table),
            Does::Macro(called) => {
                let from = table;
                proof_decl! { let ghost (was, before) = (*self, from); }
                let to = super::boxed::of_macro(called, from, first);
                proof! {
                    lemma_goes_on_itself(was);
                    lemma_macro_stage(was, before, to, *of, first);
                }
                return Made {
                    table: to,
                    left_out: None,
                };
            }
            Does::Makeresults(false) if first => match super::started::made_rows(of) {
                Some(table) => {
                    proof! {
                        lemma_goes_on_itself(*self);
                        let was = *self;
                        if was.elements() == Map::empty() && whole_seconds(was.whole()) {
                            assert(flows(was, table, made_may(was.whole(), *of)));
                        }
                    }
                    return Made {
                        table,
                        left_out: None,
                    };
                }
                None => Err(table),
            },
            Does::Inputlookup(Some(asks)) if first => super::filed::of_file(self, of, asks, table),
            Does::Lookup(Some(asks)) => super::looked::looked(self, of, asks, table),
            Does::Mvexpand(Some(name)) => super::spread::spread(self, of, name.as_str(), table),
            Does::Top(_) => super::ranked::topped(self, of, table),
            Does::Tstats(tstats) if first => match super::tallied::tallied(self, of, tstats) {
                Some(table) => Ok(table),
                None => Err(table),
            },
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
                Ok(to) => (forall|first: bool| stage_said(*old(self), table, *final(self), to, *of, first))
                    && carries(*old(self), table, *final(self), to),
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
            lemma_aside_goes_on(*self, *old(self));
            lemma_carries_over(*old(self), from, *self, to);
        }
        Ok(to)
    }

    /// `eval`: each assignment writes one column, and reads what those before it wrote.
    #[verus_spec(r =>
        ensures
            match r {
                Ok(to) => (forall|first: bool| stage_said(*old(self), table, *final(self), to, *of, first))
                    && carries(*old(self), table, *final(self), to),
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
            assert(carries(was, from, *self, table)) by { reveal(evaluated); }
        }
        Ok(table)
    }

    /// A stage of a kind of which nothing is promised.
    // unproved(pending #5244)
    #[verus_verify(external_body)]
    fn other_stage(&mut self, of: &Stage, table: Table, first: bool) -> Made {
        let name = of.name.as_str();
        #[cfg(test)]
        super::untold::note("stage", name);
        let table = match &of.does {
            Does::Sort(sort) => {
                match super::mixed::sorted(self.session.profile(), of, sort, table) {
                    Ok(made) => return made,
                    Err(table) => table,
                }
            }
            Does::Dedup(dedup) => match super::mixed::deduped(self, of, dedup, table) {
                Ok(table) => return table.into(),
                Err(table) => table,
            },
            _ => table,
        };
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

    // unproved(pending #5244): only `other_stage` calls it: for a stage that no proved function
    // took, whose profile row says `Code`, and that writes the rows away or has only known options
    fn coded_stage(
        &mut self,
        name: &str,
        of: &Stage,
        table: Table,
        first: bool,
    ) -> Result<Made, Table> {
        let option = |name: &str| option(of, name);
        let made = match name {
            // Splunk's `chart` has no row at the start of a search, also of a count.
            "chart" if first => self
                .stats(of, table)?
                .filtered(Predicate::literal(Truth::False)),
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
                let tables = parts.iter().flatten().map(|p| self.pipeline(p, true));
                union(tables.collect(), true)
            }
            // Only of a column of times, which is its seconds before the rows
            // are opened: a row without the field then has an empty text there.
            "mvexpand" => {
                let Does::Mvexpand(Some(field)) = &of.does else {
                    return Err(table);
                };
                let limited = super::headed::limit_of(of)
                    .is_some_and(|n| n.is_none_or(|n| super::headed::count_of(n).is_some()));
                let timed = matches!(table.column(field).kind, Kind::Time);
                if !limited || !timed || field == "_time" || table.is_arrival(field) {
                    return Err(table);
                }
                let seconds = super::counted::texts(&self.field(field, &table));
                let table = put(table, field, seconds, Column::one(Kind::Text));
                super::spread::spread(self, of, field, table)?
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

    // unproved(pending #5244): only a `rename` that `renamed::renamed` gives back comes here: a
    // pair with a `*`, or pairs that meet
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
    // unproved(pending #5244): only `erex`, and a `rex` that `extracted::extracted` gives back: an
    // option other than `field` and `max_match`, a `max_match` but 0 and 1, a pattern too long for
    // its groups, a group that it cannot write, or an empty field name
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
    // unproved(pending #5244): only a `fillnull` that `filled::filled` does not take comes here:
    // one without names, with an option but one `value`, or of an empty name, a `*`, `_time` or a
    // column of times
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
    // unproved(pending #5244): only what `headed::headed` and `turned::tailed` give back comes
    // here: a condition, another option than `limit`, both a number and `limit`, 0, or no number
    // that they read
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

    // unproved(pending #5244): reached by `append` and `join` after the first stage; an `append`
    // that only streams, after stages that do, goes to `Lowering::woven_rows` instead
    fn with_subsearch(&mut self, of: &Stage, table: Table) -> Result<Table, Table> {
        match &of.does {
            Does::Append(Some(pipeline)) if of.options.is_empty() => {
                let inner = self.pipeline(pipeline, true);
                self.slow();
                let order = inner.running(self.session.profile);
                let most = Limit::by(Who::Default, MOST_OF_A_JOIN);
                let inner = inner.with(|plan| plan.keep(most, Keys::None, order));
                Ok(union(vec![table, inner], false))
            }
            Does::Join(Some(pipeline), names, later) => {
                self.join(of, pipeline, names, later, table)
            }
            _ => Err(table),
        }
    }

    // unproved(pending #5244): `Lowering::partnered` is proved, and that the subsearch gives its
    // rows is for the theorem of a whole search.
    fn join(
        &mut self,
        of: &Stage,
        pipeline: &Pipeline,
        names: &[String],
        later: &[String],
        table: Table,
    ) -> Result<Table, Table> {
        let Some(how) = super::joined::asked(of) else {
            return Err(table);
        };
        if !super::appended::are_keys(names) {
            // Without a name, every field that both have; Splunk refuses one that is there twice.
            return Err(table);
        }
        let inner = self.pipeline(pipeline, true);
        self.slow();
        Ok(self.partnered(table, inner, names, later, how))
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

    // unproved(pending #5244): only an `inputlookup` at the start of a search that
    // `filed::of_file` gives back comes here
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

    // unproved(pending #5244): only a `convert` that `converted::dated` gives back comes here: an
    // option but `timeformat`, a format that a module writes otherwise, or functions that are not
    // at most 16 `ctime` of names that are told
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

/// The number that a text starts with, after the blanks at its start.
#[verus_verify]
pub(in crate::spl) const NUMBER: &str = r"^[\t-\r ]*([+-]?(?:\d+\.?\d*|\.\d+)(?:[eE][+-]?\d+)?)";

/// The part of a text that [`NUMBER`] finds, or its group.
#[verus_spec(r =>
    ensures
        plainly(r.formal()),
        forall|w: World, at: Scope, v: Value| #[trigger] worth(w, of, at, v) && (v is Str || v is Missing)
            ==> worth(w, r, at, part_value(NUMBER@, group as nat, v)),
)]
pub(super) fn numbered(of: Term, group: u32) -> Term {
    super::mixed::part_of(of, NUMBER, group)
}

/// `num` of `convert`: of each value the number it starts with, as it is written.
// unproved(pending #5244): only the old `convert` calls it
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

/// Rows that stay where they are when the columns for which `lost` holds change: their keys
/// become columns of the module's own.
// unproved(pending #5244): only `moved` calls it, so only the old `rename` reaches it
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

// unproved(pending #5244): only the old `rename` calls it, for what `renamed::renamed` gives back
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
// unproved(pending #5244): only the old `rename` calls it, for what `renamed::renamed` gives back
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
// unproved(pending #5244): only `pinned` calls it, so only the old `rename` reaches it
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
// unproved(pending #5244): only the old `rex` calls it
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
// unproved(library): what it says is of `regex_syntax`'s tree of a pattern, which Verus does not
// read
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
// unproved(library): what it says is of `regex_syntax`'s tree of a pattern, which Verus does not
// read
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
