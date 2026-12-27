//! The commands.
//!
//! Verus: out of scope (rule 4): it reads a `rowan` tree; `crate::seal` checks what it
//! makes

use std::collections::BTreeMap;

use opentide_spl::SyntaxKind as K;
use opentide_spl::SyntaxNode as Node;

use super::expression::{groups, is, macro_box, matches, swapped};
use super::statistics::glob;
use super::table::{Clock, Column, Kind, Running, Table, full, number, own, whole};
use super::tree::{self, child, flag, nodes, options, text, value};
use super::{At, Lowering, Made, plan};
use crate::form::{
    Agg, Aggregate, Argument, Constant, From as Who, Json, Keys, Limit, Op, Plan, Predicate, Term,
};
use crate::profile::Lowers;
use crate::words::{
    As, BoxRows, Case, Clash, Dialect, DropKeep, JoinKind, Maps, MissingKey, OnEmpty, Truth,
};

/// `limits.conf`, `[subsearch] maxout`.
pub(super) const MOST_OF_A_SUBSEARCH: u32 = 10_000;
/// `limits.conf`, `[join] subsearch_maxout`, and `append`'s `maxout`.
const MOST_OF_A_JOIN: u32 = 50_000;
/// What `sort` keeps when it is given no number.
const MOST_SORTED: u32 = 10_000;

/// The words of an argument list between its options.
pub(super) fn arguments(of: &Node) -> Vec<Node> {
    child(of, K::ARGUMENT_LIST)
        .map(|list| nodes(&list))
        .unwrap_or_default()
        .into_iter()
        .filter(|n| n.kind() != K::COMMAND_OPTION)
        .collect()
}

/// Whether a lookup names a table, keys and outputs, and no output twice. A
/// text without a character is no name. One
/// without them takes every column of a table that the search does not list.
fn fits(name: &str, keys: &[(String, String)], outputs: &[(String, String)]) -> bool {
    let twice = (outputs.iter().enumerate())
        .any(|(i, (_, alias))| outputs[..i].iter().any(|(_, other)| other == alias));
    let unnamed = (keys.iter().chain(outputs)).any(|(of, alias)| of.is_empty() || alias.is_empty());
    !name.is_empty() && !keys.is_empty() && !outputs.is_empty() && !twice && !unnamed
}

/// The names a stage lists, `None` where one is no name.
fn listed(of: &Node) -> Option<Vec<String>> {
    of.children()
        .filter(|n| !matches!(n.kind(), K::COMMAND_OPTION | K::DEDUP_OPTION))
        .map(|n| match n.kind() {
            K::IDENTIFIER | K::STR | K::GLOB => Some(tree::name(&n)),
            _ => None,
        })
        .collect()
}

/// `a as b`: the two names of an item.
fn pair(of: &Node) -> Option<(String, String)> {
    match nodes(of).as_slice() {
        // `count(x)` is a column's name. A condition is none, and would be lost.
        [old, new] if tree::has(of, K::AS_KW) && ![old, new].into_iter().any(tree::joins) => {
            Some((tree::name(old), tree::name(new)))
        }
        _ => None,
    }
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

impl Lowering<'_> {
    /// One stage over the rows before it.
    pub(super) fn stage(&mut self, of: &Node, table: Table, first: bool) -> Made {
        let name = tree::command(of);
        match of.kind() {
            K::BARE_SEARCH | K::SEARCH_COMMAND => {
                return self.search_stage(of, table, first).into();
            }
            K::MACRO_CALL => {
                let of = macro_box(of, Vec::new());
                let inputs = if first { Vec::new() } else { vec![table.plan] };
                return Table::unknown(Plan::boxed(of, inputs, BoxRows::Any)).into();
            }
            _ => {}
        }
        let profile = self.session.profile;
        match profile.row("command", &name).map(|r| &r.lowers) {
            Some(Lowers::Nothing(_)) => {
                return Made {
                    table,
                    left_out: Some("it changes how the results are shown or run, and no alert"),
                };
            }
            // What `regex` tests is written as an option is.
            Some(Lowers::Code(_))
                if name == "regex"
                    || WRITES.contains(&name.as_str())
                    || self.options_known(&name, of) =>
            {
                match self.coded_stage(&name, of, table, first) {
                    Ok(made) => return made,
                    Err(table) => return self.box_stage(&name, of, table, first).into(),
                }
            }
            _ => {}
        }
        self.box_stage(&name, of, table, first).into()
    }

    /// Whether the profile has every option a stage writes, as one the code
    /// reads or one that changes nothing.
    fn options_known(&self, name: &str, of: &Node) -> bool {
        options(of).iter().all(|(option, of)| {
            // The value is one word. A condition in it would be lost.
            if tree::joins(of) {
                return false;
            }
            let row = format!("{name}:{option}");
            matches!(
                self.session.profile.row("option", &row).map(|r| &r.lowers),
                Some(Lowers::Code(_) | Lowers::Nothing(_))
            )
        })
    }

    /// A stage as a box, with what is known of its answer.
    fn box_stage(&mut self, name: &str, of: &Node, table: Table, first: bool) -> Table {
        let args = self.box_arguments(of);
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
            after.columns = BTreeMap::new();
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
    fn sets(&self, name: &str, of: &Node) -> Option<Vec<String>> {
        let options = options(of);
        let option = |name: &str| {
            options
                .iter()
                .find(|(n, _)| n == name)
                .map(|(_, of)| value(of))
        };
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
                let path = option("path").or_else(|| {
                    of.children()
                        .find(|n| matches!(n.kind(), K::IDENTIFIER | K::STR))
                        .map(|n| tree::name(&n))
                });
                option("output").or(path).map(|n| vec![n])
            }
            "makemv" => listed_field(of).map(|n| vec![n]),
            _ => None,
        }
    }

    fn box_arguments(&self, of: &Node) -> Vec<Argument> {
        let list = child(of, K::ARGUMENT_LIST);
        let parts = nodes(list.as_ref().unwrap_or(of));
        if parts.len() > 100 {
            return vec![Argument::Of(Term::text(&text(of)))];
        }
        parts
            .iter()
            .map(|part| {
                if matches!(
                    part.kind(),
                    K::COMMAND_OPTION | K::DEDUP_OPTION | K::TSTATS_OPTION
                ) {
                    let written = text(part);
                    let name = written.split('=').next().unwrap_or_default().trim();
                    Argument::Named(name.to_owned(), Term::text(&value(part)))
                } else {
                    Argument::Of(Term::text(&text(part)))
                }
            })
            .collect()
    }

    /// The events, which `index=` and the other terms narrow.
    fn search_stage(&mut self, of: &Node, table: Table, first: bool) -> Table {
        let terms = if of.kind() == K::BARE_SEARCH {
            Some(of.clone())
        } else {
            child(of, K::SEARCH_EXPRESSION)
        };
        let table = if first {
            Table::events(plan(&["events".to_owned()]))
        } else {
            table
        };
        let Some(terms) = terms else {
            return table.with(|plan| plan.filter(Predicate::literal(Truth::True)));
        };
        let (test, times) = self.searched(&terms, &table, first);
        let test = test.unwrap_or_else(|| Predicate::literal(Truth::True));
        let plan = self.window(table.plan, &times).filter(test);
        Table { plan, ..table }
    }

    #[expect(clippy::too_many_lines, reason = "one arm for each command")]
    fn coded_stage(
        &mut self,
        name: &str,
        of: &Node,
        table: Table,
        first: bool,
    ) -> Result<Made, Table> {
        let options = options(of);
        let option = |name: &str| options.iter().find(|(n, _)| n == name).map(|(_, of)| of);
        let made = match name {
            "where" => {
                let Some(test) = of.children().next() else {
                    return Err(table);
                };
                let test = self.test(&test, &table);
                table.with(|plan| plan.filter(test))
            }
            "eval" => self.eval(of, table)?,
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
                let by = value_after(of, K::DELIM_KW);
                let (Some(by), Some(field), true) = (by, listed_field(of), options.is_empty())
                else {
                    return Err(table);
                };
                if by.is_empty() {
                    return Err(table);
                }
                let read = self.field(&field, &table).plain();
                let cut = Term::call("split", vec![read, Term::text(&by)]).with("lists", "each");
                let some = is(Term::element("it"), Op::Eq(None), Term::text("")).negated();
                let kept = Term::call("list_filter", vec![cut])
                    .with("as", "it")
                    .with("where", some);
                put(table, &field, full(kept), Column::TEXT)
            }
            "nomv" => {
                let Some(field) = arguments(of).first().map(tree::name) else {
                    return Err(table);
                };
                if !table.column(&field).evaluated {
                    return Err(table);
                }
                let read = self.field(&field, &table).plain();
                let one = Term::call("join", vec![read, Term::text("\n")]);
                put(table, &field, one, Column::one(Kind::Text))
            }
            "mvexpand" => {
                let field = of
                    .children()
                    .find(|n| matches!(n.kind(), K::IDENTIFIER | K::STR));
                let limit = option("limit").map(value);
                let (Some(field), None | Some("0")) = (field, limit.as_deref()) else {
                    return Err(table);
                };
                self.mvexpand(&tree::name(&field), self.place(of), table)
            }
            "append" | "join" => self.with_subsearch(name, of, table)?,
            "multisearch" => {
                let parts: Vec<Node> = arguments(of);
                if parts.len() < 2 || parts.iter().any(|p| p.kind() != K::SUBSEARCH) {
                    return Err(table);
                }
                let tables: Vec<Table> = parts
                    .iter()
                    .filter_map(|p| child(p, K::PIPELINE))
                    .map(|p| self.pipeline(&p))
                    .collect();
                union(tables)
            }
            "lookup" => self.lookup(of, table)?,
            "inputlookup" if first => self.inputlookup(of, table)?,
            "makeresults" if first => {
                let count = match option("count").map(|o| value(o).parse::<usize>()) {
                    None => 1,
                    Some(Ok(n)) if n <= 1000 => n,
                    Some(_) => return Err(table),
                };
                if !arguments(of).is_empty() {
                    return Err(table);
                }
                let rows = (0..count).map(|_| vec![Term::now()]).collect();
                let plan = Plan::values(vec!["_time".to_owned()], rows);
                let columns = BTreeMap::from([("_time".to_owned(), Column::one(Kind::Time))]);
                Table::of(plan, columns, Running::Unknown)
            }
            "strcat" => {
                let parts = arguments(of);
                let Some((into, parts)) = parts.split_last() else {
                    return Err(table);
                };
                let parts: Vec<Term> = parts
                    .iter()
                    .map(|part| match part.kind() {
                        K::STR => Term::text(&tree::name(part)),
                        _ => self.field(&tree::name(part), &table).plain(),
                    })
                    .collect();
                let of = Term::call("concat", parts).with("missing", "");
                put(table, &tree::name(into), of, Column::one(Kind::Str))
            }
            "convert" => self.convert(of, table)?,
            _ if WRITES.contains(&name) => {
                // A test run of `collect` writes nothing and changes the rows.
                if option("testmode").is_some() {
                    return Err(table);
                }
                // A connective is no part of where the rows go, and a `write`
                // would leave it out.
                if tree::joins(of) {
                    return Err(table);
                }
                let target = match name {
                    "outputlookup" => of
                        .children()
                        .find(|n| matches!(n.kind(), K::IDENTIFIER | K::STR))
                        .map(|n| tree::name(&n)),
                    _ => option("index")
                        .map(value)
                        .or_else(|| arguments(of).first().map(tree::name)),
                };
                let target = format!("{name}:{}", target.unwrap_or_default());
                table.with(|plan| plan.write(target.trim_end_matches(':')))
            }
            _ => return Err(table),
        };
        Ok(made.into())
    }

    fn eval(&mut self, of: &Node, table: Table) -> Result<Table, Table> {
        let all: Vec<Node> = nodes(of);
        if all.is_empty()
            || all
                .iter()
                .any(|a| a.kind() != K::ASSIGNMENT || tree::has(a, K::MINUS))
            // `eval "a{f}"=1` sets the field that `a` and the value of `f` name.
            || all
                .iter()
                .filter_map(|a| a.children().next())
                .any(|name| tree::name(&name).contains('{'))
        {
            return Err(table);
        }
        let mut table = table;
        let last = all.len() - 1;
        for (i, one) in all.iter().enumerate() {
            let parts = nodes(one);
            let [name, value] = parts.as_slice() else {
                return Err(table);
            };
            let name = tree::name(name);
            let made = self.value(value, &table);
            let column = Column {
                kind: made.kind,
                list: made.list,
                evaluated: true,
            };
            table = put(table, &name, made.term, column);
            if i < last {
                // The last map is the stage's.
                let (span, via) = self.place(one);
                table.plan = self.session.eased(table.plan.at(span, &via));
            }
        }
        Ok(table)
    }

    fn columns(&mut self, only: bool, of: &Node, table: Table) -> Result<Made, Table> {
        let Some(names) = listed(of) else {
            return Err(table);
        };
        let drops = !only && tree::has(of, K::MINUS);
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
        for name in &names {
            if name.contains('*') {
                if !table.closed {
                    // What `_*` hides is Splunk's own, and no result has it.
                    if drops && name == "_*" {
                        chosen.extend(["_raw".to_owned(), "_time".to_owned()]);
                        continue;
                    }
                    return Err(table);
                }
                chosen.extend(table.columns.keys().filter(|c| glob(c, name)).cloned());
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
    pub(super) fn project(&mut self, chosen: Vec<String>, closes: bool, table: Table) -> Table {
        let table = pinned(table, |read| {
            !read.starts_with('$') && !chosen.iter().any(|n| own(n) == read)
        });
        let mut columns = BTreeMap::new();
        let mut set = Vec::new();
        let mut keep = Vec::new();
        for name in chosen {
            if !table.may_have(&name) || columns.contains_key(&name) {
                continue;
            }
            columns.insert(name.clone(), table.column(&name));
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

    fn rename(&mut self, of: &Node, table: Table) -> Result<Table, Table> {
        let Some(pairs) = nodes(of).iter().map(pair).collect::<Option<Vec<_>>>() else {
            return Err(table);
        };
        let mut all: Vec<(String, String)> = Vec::new();
        for (old, new) in pairs {
            let stars = |of: &str| of.matches('*').count();
            if stars(&old) == 0 && stars(&new) == 0 {
                all.push((old, new));
            } else if table.closed && stars(&old) == 1 && stars(&new) == 1 && all.is_empty() {
                let (before, after) = old.split_once('*').unwrap_or_default();
                all.extend(table.columns.keys().filter_map(|name| {
                    let inner = name.strip_prefix(before)?.strip_suffix(after)?;
                    Some((name.clone(), new.replacen('*', inner, 1)))
                }));
            } else {
                return Err(table);
            }
        }
        all.retain(|(old, new)| old != new);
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
        let (span, via) = self.place(of);
        Ok(table.with(|plan| plan.at(span, &via)))
    }

    fn regex(&mut self, of: &Node, table: Table) -> Result<Table, Table> {
        let Some(list) = child(of, K::ARGUMENT_LIST) else {
            return Err(table);
        };
        let parts = nodes(&list);
        let [part] = parts.as_slice() else {
            return Err(table);
        };
        let written = text(part);
        let (field, not, pattern) = match part.kind() {
            K::STR => ("_raw".to_owned(), false, written.as_str()),
            K::COMMAND_OPTION | K::COMPARISON => {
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
                let name = tree::quoted(name).map_or(name, |(inside, _)| inside);
                (name.to_owned(), not, rest.trim())
            }
            _ => return Err(table),
        };
        let Some((pattern, _)) = tree::quoted(pattern) else {
            return Err(table);
        };
        let of = self.field(&field, &table).plain();
        let test = matches(of, &tree::unescaped(pattern));
        let test = if not {
            // A row without the field stays.
            test.negated().with("missing", true)
        } else {
            test
        };
        Ok(table.with(|plan| plan.filter(test)))
    }

    fn rex(&mut self, of: &Node, table: Table) -> Result<Table, Table> {
        let options = options(of);
        let option = |name: &str| options.iter().find(|(n, _)| n == name).map(|(_, of)| of);
        let field = option("field").map_or_else(|| "_raw".to_owned(), value);
        let strings: Vec<Node> = of.children().filter(|n| n.kind() == K::STR).collect();
        let [pattern] = strings.as_slice() else {
            return Err(table);
        };
        let written = text(pattern);
        let Some((inside, _)) = tree::quoted(&written) else {
            return Err(table);
        };
        let read = self.field(&field, &table).plain();
        if let Some(mode) = option("mode") {
            if value(mode) != "sed" || option("max_match").is_some() {
                return Err(table);
            }
            let Some((regex, new, first)) = sed(inside) else {
                return Err(table);
            };
            let column = Column {
                kind: Kind::Text,
                ..table.column(&field)
            };
            let term = if column.list {
                let one = swapped(Term::element("it"), &regex, &new, first);
                Term::call("list_map", vec![read])
                    .with("as", "it")
                    .with("do", one)
            } else {
                swapped(read, &regex, &new, first)
            };
            return Ok(put(table, &field, term, column));
        }
        let Some(all) = option("max_match").map_or(Some(false), |o| match value(o).as_str() {
            "1" => Some(false),
            "0" => Some(true),
            _ => None,
        }) else {
            return Err(table);
        };
        let regex = tree::unescaped(inside);
        let names = named_groups(&regex);
        if names.is_empty() || names.contains(&field) {
            return Err(table);
        }
        let (pattern, case) = super::expression::pattern(&regex);
        let mut set = Vec::new();
        for name in &names {
            let mut found = Term::call("capture", vec![read.again()])
                .with("pattern", pattern)
                .with("dialect", Dialect::Pcre)
                .with("case", case)
                .with("group", name.as_str())
                .with("lists", "each");
            if all {
                found = found.with("all", true);
            }
            if table.may_have(name) {
                // What a field has already stays, with the new values after it.
                let old = self.field(name, &table).plain();
                found = full(Term::call("list_concat", vec![old, found]));
            }
            set.push((own(name), found));
        }
        let mut table = table.with(|plan| plan.map(set));
        for name in &names {
            table.set(name, Column::TEXT);
        }
        Ok(table)
    }

    fn fillnull(&mut self, of: &Node, table: Table) -> Result<Table, Table> {
        let options = options(of);
        let with = options
            .iter()
            .find(|(n, _)| n == "value")
            .map_or_else(|| "0".to_owned(), |(_, of)| value(of));
        let Some(mut names) = listed(of) else {
            return Err(table);
        };
        if names.is_empty() && table.closed {
            names = table.columns.keys().cloned().collect();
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
            set.push((
                own(name),
                Term::call("coalesce", vec![of, Term::text(&with)]),
            ));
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

    fn head(&mut self, head: bool, of: &Node, table: Table) -> Result<Table, Table> {
        let options = options(of);
        // `head (x>1)` reads up to the first row that is not so.
        if of
            .children()
            .any(|n| !matches!(n.kind(), K::NUMBER | K::COMMAND_OPTION))
        {
            return Err(table);
        }
        let number = child(of, K::NUMBER).map(|n| text(&n)).or_else(|| {
            options
                .iter()
                .find(|(n, _)| n == "limit")
                .map(|(_, of)| value(of))
        });
        let limit = match number.map(|n| n.parse::<u32>()) {
            None if of.children().next().is_some() => return Err(table),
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
    fn sort_keys(&self, items: &[Node], turned: bool, table: &Table) -> Option<Vec<(Term, bool)>> {
        let mut keys = Vec::new();
        let mut all_down = false;
        for item in items {
            let inner = item.children().next()?;
            let signs = tree::tokens(item);
            let start = usize::from(item.text_range().start());
            // `- a b` is descending by both, and `-a b` by the first alone.
            let apart = usize::from(inner.text_range().start()) > start + 1;
            let down = match signs.first() {
                Some(K::MINUS) => {
                    all_down = apart;
                    true
                }
                Some(K::PLUS) => {
                    all_down = false;
                    false
                }
                _ => all_down,
            };
            let down = down != turned;
            let (how, name) = if inner.kind() == K::FUNCTION_CALL {
                let parts = nodes(&inner);
                let [how, name] = parts.as_slice() else {
                    return None;
                };
                (tree::word(how), tree::name(name))
            } else {
                ("auto".to_owned(), tree::name(&inner))
            };
            let of = self.field(&name, table);
            let cast = |to: &str| Term::call("cast", vec![of.plain()]).with("to", to);
            match (how.as_str(), of.kind) {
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

    fn sort(&mut self, of: &Node, table: Table) -> Result<Made, Table> {
        let items: Vec<Node> = of.children().filter(|n| n.kind() == K::SORT_ITEM).collect();
        let turned = tree::tokens(of)
            .iter()
            .any(|k| matches!(k, K::DESC_KW | K::D_KW));
        let options = options(of);
        let number = child(of, K::NUMBER)
            .map(|n| text(&n))
            .or_else(|| options.first().map(|(_, of)| value(of)));
        let limit = match number.map(|n| n.parse::<u32>()) {
            None => Some(Limit::by(Who::Default, MOST_SORTED)),
            Some(Ok(0)) => None,
            Some(Ok(n)) => Some(Limit::stated(n)),
            Some(Err(_)) => return Err(table),
        };
        let Some(keys) = self.sort_keys(&items, turned, &table) else {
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

    fn dedup(&mut self, of: &Node, table: Table) -> Result<Table, Table> {
        let mut names = Vec::new();
        let mut items = Vec::new();
        for part in of.children() {
            match part.kind() {
                K::IDENTIFIER | K::STR => names.push(tree::name(&part)),
                K::SORT_ITEM => items.push(part),
                K::NUMBER | K::DEDUP_OPTION => {}
                _ => return Err(table),
            }
        }
        let mut empty = MissingKey::Drop;
        for (name, option) in options(of) {
            match (name.as_str(), flag(&option)) {
                ("keepempty", Some(true)) => empty = MissingKey::Alone,
                (_, Some(false)) => {}
                _ => return Err(table),
            }
        }
        let n = match child(of, K::NUMBER).map(|n| text(&n).parse::<u32>()) {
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
            let Some(by) = self.sort_keys(&items, false, &table) else {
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

    fn mvexpand(&mut self, name: &str, place: At, table: Table) -> Table {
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
        let (span, via) = place;
        table.with(|plan| {
            plan.expand(
                vec![(field.clone(), field.clone())],
                DropKeep::Keep,
                DropKeep::Keep,
                Maps::One,
            )
            .with("index", index.as_str())
            .at(span, &via)
            .map(vec![(field, filled)])
            .at(span, &via)
        })
    }

    fn with_subsearch(&mut self, name: &str, of: &Node, table: Table) -> Result<Table, Table> {
        let search = child(of, K::SUBSEARCH)
            .or_else(|| arguments(of).into_iter().find(|n| n.kind() == K::SUBSEARCH));
        let Some(pipeline) = search.and_then(|s| child(&s, K::PIPELINE)) else {
            return Err(table);
        };
        if name == "append" {
            let inner = self.pipeline(&pipeline);
            self.slow();
            let order = inner.running(self.session.profile);
            let most = Limit::by(Who::Default, MOST_OF_A_JOIN);
            let inner = inner.with(|plan| plan.keep(most, Keys::None, order));
            return Ok(union(vec![table, inner]));
        }
        self.join(of, &pipeline, table)
    }

    fn join(&mut self, of: &Node, pipeline: &Node, table: Table) -> Result<Table, Table> {
        let mut kind = JoinKind::Inner;
        let mut max = Some(Limit::by(Who::Default, 1));
        let mut right_wins = true;
        for (name, option) in options(of) {
            let said = value(&option);
            match (name.as_str(), said.as_str()) {
                ("type", "inner") => {}
                ("type", "left" | "outer") => kind = JoinKind::Left,
                ("max", "0") => max = None,
                ("max", n) => match n.parse::<u32>() {
                    Ok(n) => max = Some(Limit::stated(n)),
                    Err(_) => return Err(table),
                },
                ("overwrite", _) => match flag(&option) {
                    Some(wins) => right_wins = wins,
                    None => return Err(table),
                },
                _ => return Err(table),
            }
        }
        if child(of, K::MACRO_CALL).is_some() {
            return Err(table);
        }
        let names: Vec<String> = of
            .children()
            // `sum(x)` is a column's name.
            .filter(|n| matches!(n.kind(), K::IDENTIFIER | K::STR | K::FUNCTION_CALL))
            .map(|n| tree::name(&n))
            .collect();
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
        let internal = inner.columns.keys().filter(|n| n.starts_with('_'));
        left_out.extend(internal.cloned());
        left_out.sort();
        left_out.dedup();
        let right = right.without(left_out);
        let clash = if right_wins {
            Clash::Right
        } else {
            Clash::Left
        };
        let mut columns = table.columns.clone();
        for (name, column) in inner.columns.iter().filter(|(n, _)| !n.starts_with('_')) {
            let both = columns.get(name).copied();
            let same = both.is_none_or(|b| b.kind == column.kind) && table.closed;
            columns.insert(
                name.clone(),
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
            order: Running::Unknown,
        })
    }

    fn lookup(&mut self, of: &Node, table: Table) -> Result<Table, Table> {
        let mut name = None;
        let mut keys = Vec::new();
        let mut outputs = Vec::new();
        let mut only_new = false;
        let mut after = false;
        for part in of.children_with_tokens() {
            match part.kind() {
                K::OUTPUT_KW => after = true,
                K::OUTPUTNEW_KW => (after, only_new) = (true, true),
                K::LOOKUP_FIELD => {
                    let Some(part) = part.as_node() else { continue };
                    let Some(field) = part.children().next().map(|n| tree::name(&n)) else {
                        return Err(table);
                    };
                    let alias = child(part, K::LOOKUP_ALIAS).and_then(|a| a.children().next());
                    if alias.as_ref().is_some_and(|n| n.kind() == K::MACRO_CALL) {
                        return Err(table);
                    }
                    let alias = alias
                        .map_or_else(|| field.clone(), |n| tree::name(&n));
                    if after {
                        outputs.push((field, alias));
                    } else {
                        keys.push((field, alias));
                    }
                }
                K::IDENTIFIER | K::STR if name.is_none() => {
                    name = part.as_node().map(tree::name);
                }
                K::MACRO_CALL | K::SUBSEARCH => return Err(table),
                _ => {}
            }
        }
        let Some(name) = name.filter(|name| fits(name, &keys, &outputs)) else {
            return Err(table);
        };
        let mut read: Vec<String> = keys.iter().chain(&outputs).map(|(c, _)| own(c)).collect();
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
        let rows = Plan::reference(&name, read)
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
        for (_, field) in &outputs {
            table.set(field, Column::TEXT);
        }
        Ok(table)
    }

    fn inputlookup(&mut self, of: &Node, table: Table) -> Result<Table, Table> {
        let Some(name) = of
            .children()
            .find(|n| matches!(n.kind(), K::IDENTIFIER | K::STR))
            .filter(|n| !tree::name(n).is_empty())
        else {
            return Err(table);
        };
        // The table's columns are those the search names from here on: what
        // reads the others is a stage that names them.
        let mut columns = std::collections::BTreeSet::new();
        let after = std::iter::once(of.clone())
            .chain(std::iter::successors(of.next_sibling(), Node::next_sibling).take(200));
        for stage in after {
            for node in stage.descendants() {
                if matches!(node.kind(), K::IDENTIFIER | K::STR) && node != name {
                    let column = own(&tree::name(&node));
                    if !column.is_empty() {
                        columns.insert(column);
                    }
                }
            }
        }
        let plan = Plan::reference(&tree::name(&name), columns.into_iter().collect());
        let table = Table {
            order: Running::Unknown,
            ..Table::unknown(plan)
        };
        Ok(self.kept(table, child(of, K::SEARCH_EXPRESSION)))
    }

    fn convert(&mut self, of: &Node, table: Table) -> Result<Table, Table> {
        let options = options(of);
        let format = options
            .iter()
            .find(|(n, _)| n == "timeformat")
            .map_or_else(|| "%m/%d/%Y %H:%M:%S".to_owned(), |(_, of)| value(of));
        let Some(format) = super::time::format(&format) else {
            return Err(table);
        };
        let parts = arguments(of);
        let mut parts = parts.iter().peekable();
        let mut set = Vec::new();
        while let Some(call) = parts.next() {
            let inner = nodes(call);
            let (K::FUNCTION_CALL, [how, field]) = (call.kind(), inner.as_slice()) else {
                return Err(table);
            };
            if field.kind() == K::MACRO_CALL {
                return Err(table);
            }
            let field = tree::name(field);
            let mut into = field.clone();
            if parts.peek().is_some_and(|p| tree::word(p) == "as") {
                parts.next();
                match parts.next() {
                    Some(name) if name.kind() == K::MACRO_CALL => return Err(table),
                    Some(name) => into = tree::name(name),
                    None => return Err(table),
                }
            }
            if field.contains('*') {
                return Err(table);
            }
            let read = self.field(&field, &table);
            let made = match tree::word(how).as_str() {
                "ctime" => {
                    let at = super::expression::timed(read);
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

/// The rows of several tables.
fn union(tables: Vec<Table>) -> Table {
    let mut columns: BTreeMap<String, Column> = BTreeMap::new();
    let closed = tables.iter().all(|t| t.closed);
    let clocks: Vec<Clock> = tables.iter().map(|t| t.clock).collect();
    // Rows with the event's own time beside rows with a column of that name have
    // the column alone.
    let own_time = clocks.iter().all(|c| *c == Clock::Own);
    let mut plans = Vec::new();
    let mut times = Vec::new();
    for mut table in tables {
        if !own_time && table.clock == Clock::Own {
            let time = table.read("_time");
            table = put(table, "_time", time, Column::one(Kind::Time));
        }
        if table.clock == Clock::Column {
            times.push(table.column("_time").kind);
        }
        for (name, column) in table.columns {
            let both = columns.get(&name).copied();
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
        columns.insert("_time".to_owned(), Column::one(same.unwrap_or(Kind::Text)));
    }
    Table {
        plan: Plan::union(plans),
        columns,
        closed,
        clock,
        order: Running::Unknown,
    }
}

/// One new column.
pub(super) fn put(table: Table, name: &str, term: Term, column: Column) -> Table {
    let mut table = pinned(table, |read| read == own(name));
    table.set(name, column);
    table.with(|plan| plan.map(vec![(own(name), term)]))
}

/// The keys Splunk's `sort` compares a text by: the number it starts with, or
/// else the text. What starts with no number stands before or after the digits.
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

/// Rows that stay where they are when the columns that put them there change:
/// their keys become columns of the module's own.
fn pinned(table: Table, lost: impl Fn(&str) -> bool) -> Table {
    let Running::By(keys) = &table.order else {
        return table;
    };
    let mut reads = Vec::new();
    for (term, _) in keys {
        fields_of(term.draft(), &mut reads);
    }
    if !reads.iter().any(|read| lost(read)) {
        return table;
    }
    let mut set = Vec::new();
    let mut held = Vec::new();
    for (i, (term, down)) in keys.iter().enumerate() {
        let name = format!("$order{i}");
        set.push((name.clone(), term.again()));
        held.push((Term::field(&name, None), *down));
    }
    let table = table.with(|plan| plan.map(set));
    Table {
        order: Running::By(held),
        ..table
    }
}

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

/// The columns a term reads.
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

/// The field of a `makemv`: its last name, after the text of its `delim`.
fn listed_field(of: &Node) -> Option<String> {
    of.children()
        .filter(|n| matches!(n.kind(), K::IDENTIFIER | K::STR))
        .last()
        .map(|n| tree::name(&n))
}

/// The text after a word of a stage and its `=`.
fn value_after(of: &Node, word: K) -> Option<String> {
    let mut parts = of
        .children_with_tokens()
        .skip_while(|e| e.kind() != word)
        .skip(1);
    parts
        .find_map(|e| e.into_node())
        .filter(|n| matches!(n.kind(), K::STR | K::IDENTIFIER))
        .map(|n| tree::name(&n))
}

/// `s/a/b/g`: what is replaced, with what, and whether only once.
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

/// The names of a pattern's groups.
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
