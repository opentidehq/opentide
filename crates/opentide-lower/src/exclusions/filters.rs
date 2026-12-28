//! The exclusions that deploy writes beside a rule's query, not in it.
//!
//! An Elastic rule that takes `filters`, every type but `esql`, has one more filter,
//! which Elasticsearch puts beside the query, and beside each event query of an EQL
//! sequence. So [`filtered`] puts them on each `source` of the query's module: below a
//! sequence, and below the step of an event that must be missing. It reads the clauses
//! that deploy sends (`opentide_workspace::exclusions`), and no other: `term` and
//! `wildcard` of one value, and a `bool` of them.
//!
//! A Sysdig rule has one more Falco exception for each, which Falco writes after the
//! condition: [`excepted`].
//!
//! Verus: out of scope (rule 3): a format, held to the goldens of the exclusions spec

use opentide_core::json::Json as Filter;
use opentide_mir::{Checked, Kind as Is};

use super::{Entry, find, is_data, is_text};
use crate::esql::value::{Ty, stored};
use crate::falco;
use crate::form::{From, Json, Op, Plan, Predicate, Term, Unknown, Value as _};
use crate::form::{copy, list, object, text};
use crate::index::{Val, any_of, equal, negated, pure, test};
use crate::kuery::{self, Mapped, is_left_to_index, is_no_whole, literal, mapped, words};
use crate::lucene;
use crate::session::Lowered;
use crate::words::{Case, Truth, Wildcards};

/// The module `lowered` of an Elastic rule's query with its exclusions: each entry, and
/// the clause that deploy sends for it. `indices` are the rule's.
///
/// # Errors
///
/// When a clause is none that deploy writes, or the module does not check: a bug,
/// never the query's.
pub fn filtered(
    lowered: Lowered,
    entries: &[(Entry, Filter)],
    indices: &[&str],
) -> Result<Lowered, String> {
    if entries.is_empty() {
        return Ok(lowered);
    }
    let mut draft = copy(lowered.module.json());
    let read = Clauses {
        lucene: find(&draft, "language").is_some_and(|name| is_text(name, "lucene")),
        ecs: !indices.is_empty() && opentide_ecs::indices_are_ecs(indices),
    };
    let tests: Option<Vec<Predicate>> = entries
        .iter()
        .map(|(_, clause)| read.clause(clause))
        .collect();
    let tests = tests.ok_or("an exclusion's filter is not one that deploy writes")?;
    let names: Vec<&Entry> = entries.iter().map(|(entry, _)| entry).collect();
    let excluded = Excluded::of(&names, tests);
    over_sources(&mut draft, &|source| excluded.over(source));
    let module = Checked::of(draft).map_err(|problems| super::unchecked(&problems))?;
    Ok(Lowered {
        module,
        as_drafted: false,
        ..lowered
    })
}

/// The module `lowered` of a Falco condition with the exclusions of its rule: each
/// entry, and the exception that deploy sends for it. `definitions` are the rule's.
///
/// # Errors
///
/// When the module does not check: a bug, never the query's.
pub fn excepted(
    lowered: Lowered,
    entries: &[(Entry, falco::Exception)],
    definitions: &falco::Definitions,
) -> Result<Lowered, String> {
    let exceptions: Vec<&falco::Exception> = entries.iter().map(|(_, one)| one).collect();
    let mut names = Vec::new();
    let mut tests = Vec::new();
    let made = falco::excepted(&exceptions, definitions)?;
    for ((entry, _), test) in entries.iter().zip(made) {
        // One without values excludes nothing.
        if let Some(test) = test {
            let mut test = copy(test.draft());
            unplace(&mut test);
            names.push(entry);
            tests.push(Predicate::from_json(test));
        }
    }
    if tests.is_empty() {
        return Ok(lowered);
    }
    let excluded = Excluded::of(&names, tests);
    let mut draft = copy(lowered.module.json());
    let main = member(&mut draft, "plans").and_then(|plans| member(plans, "main"));
    let main = main.ok_or("the module has no plan")?;
    *main = excluded.over(copy(main));
    let module = Checked::of(draft).map_err(|problems| super::unchecked(&problems))?;
    Ok(Lowered {
        module,
        as_drafted: false,
        ..lowered
    })
}

/// The filter of some exclusions.
struct Excluded {
    /// What an event that stays meets.
    meets: Predicate,
    /// What names all of them.
    names: Json,
}

impl Excluded {
    /// Of the entries, each with the test of the events it takes away.
    fn of(entries: &[&Entry], tests: Vec<Predicate>) -> Self {
        let each = entries.iter().zip(tests);
        let tests = each.map(|(entry, test)| test.with("via", via(&[entry])));
        Self {
            meets: negated(any_of(tests.collect())),
            names: via(entries),
        }
    }

    /// The rows of a plan without what they take away.
    fn over(&self, plan: Json) -> Json {
        Plan::from_json(plan)
            .filter(self.meets.again())
            .from(From::Rule)
            .with("via", copy(&self.names))
            .json()
    }
}

/// Takes the places of a part away, and what it was expanded from.
fn unplace(part: &mut Json) {
    match &mut part.kind {
        Is::List(all) => all.iter_mut().for_each(unplace),
        Is::Object(members) => {
            members.retain(|(name, _)| !matches!(name.as_str(), "at" | "via"));
            members
                .iter_mut()
                .filter(|(name, _)| !is_data(name))
                .for_each(|(_, one)| unplace(one));
        }
        _ => {}
    }
}

fn member<'j>(of: &'j mut Json, key: &str) -> Option<&'j mut Json> {
    let Is::Object(members) = &mut of.kind else {
        return None;
    };
    members
        .iter_mut()
        .find_map(|(name, one)| (name == key).then_some(one))
}

/// What names exclusions on a part of a module.
fn via(entries: &[&Entry]) -> Json {
    let step = |entry: &&Entry| {
        let name = text(&format!("exclusion::{}", entry.name));
        object(vec![("name", name), ("definition", text(&entry.home))])
    };
    list(entries.iter().map(step).collect())
}

/// Puts `over` around every source of a module.
fn over_sources(part: &mut Json, over: &impl Fn(Json) -> Json) {
    if find(part, "node").is_some_and(|node| is_text(node, "source")) {
        *part = over(copy(part));
        return;
    }
    match &mut part.kind {
        Is::List(all) => all.iter_mut().for_each(|one| over_sources(one, over)),
        Is::Object(members) => members
            .iter_mut()
            .filter(|(name, _)| !is_data(name))
            .for_each(|(_, one)| over_sources(one, over)),
        _ => {}
    }
}

/// Reads the clauses of a filter.
struct Clauses {
    /// Whether the query is one of Lucene, whose open values these share.
    lucene: bool,
    /// Whether every index holds documents of ECS.
    ecs: bool,
}

impl Clauses {
    /// A clause; `None` where deploy writes no such one.
    fn clause(&self, of: &Filter) -> Option<Predicate> {
        let (kind, body) = only(of)?;
        let each = |all: &Filter| -> Option<Vec<Predicate>> {
            all.as_array()?.iter().map(|one| self.clause(one)).collect()
        };
        if kind == "bool" {
            return match members(body)?.as_slice() {
                [("filter", all)] => {
                    let mut all = each(all)?;
                    if all.len() == 1 {
                        all.pop()
                    } else {
                        Some(Predicate::all(all))
                    }
                }
                [("should", some), ("minimum_should_match", least)]
                    if least.as_i64() == Some(1) =>
                {
                    each(some).map(any_of)
                }
                _ => None,
            };
        }
        let (field, asked) = only(body)?;
        let (value, caseless) = match members(asked)?.as_slice() {
            [("value", value)] => (*value, false),
            [("value", value), ("case_insensitive", is)] => (*value, is.as_bool()?),
            _ => return None,
        };
        match kind {
            "term" => Some(self.term(field, value, caseless)),
            "wildcard" => self.wildcard(field, value.as_str()?, caseless),
            _ => None,
        }
    }

    /// The value that a clause asks of, and how it is mapped.
    fn field(&self, name: &str) -> (Term, Mapped) {
        let column = if name == "@timestamp" {
            "$time".to_owned()
        } else {
            stored(name)
        };
        (Term::field(&column, None), mapped(name, self.ecs))
    }

    /// The index says whether the field keeps its values whole, as `kept` has it, or
    /// is cut into words, as `words` has it.
    fn either(&self, field: &str, kept: Predicate, words: Predicate) -> Predicate {
        let profile = if self.lucene {
            lucene::profile(opentide_lucene::Dialect::Elastic)
        } else {
            kuery::profile()
        };
        let mut why: Unknown = profile.unknown("mapping");
        why.id = format!("{}:{field}", why.id);
        Predicate::open(&why, kept, words)
    }

    /// `term`: the field has the value.
    // unproved(pending #5252)
    fn term(&self, field: &str, value: &Filter, caseless: bool) -> Predicate {
        let (of, is) = self.field(field);
        let says = value.to_text();
        let quoted = value.as_str().is_some();
        let typed = |ty: Ty| {
            if matches!(ty, Ty::Int | Ty::Long) && is_no_whole(&says) {
                // No whole number is.
                return Predicate::literal(Truth::False);
            }
            // A `long` and a `double` field may read it as two numbers.
            if ty == Ty::Unknown && is_left_to_index(&says) {
                return boxed("term", &of, &says);
            }
            let (literal, readings) = literal(&says, quoted, ty);
            equal(&Val::new(of.again(), ty), &literal, readings)
        };
        // Elasticsearch refuses `case_insensitive` of any type but a text.
        let kept = || {
            let case = Some(Case::Ascii.into());
            test(of.again(), Op::Eq(case), vec![Term::text(&says)])
        };
        // One word of the field is the value, which is not cut.
        let word = || {
            if words::plain(&says) {
                words::found(&of, &says, false)
            } else {
                boxed("term", &of, &says)
            }
        };
        match is {
            Mapped::Value(Ty::Text, _) if caseless => kept(),
            Mapped::Value(ty, _) => typed(ty),
            Mapped::Words => word(),
            Mapped::Rounded | Mapped::Other => boxed("term", &of, &says),
            Mapped::Unknown => {
                let whole = if caseless { kept() } else { typed(Ty::Unknown) };
                self.either(field, whole, word())
            }
        }
    }

    /// `wildcard`: the field has a value like the pattern.
    fn wildcard(&self, field: &str, pattern: &str, caseless: bool) -> Option<Predicate> {
        let (of, is) = self.field(field);
        let kept = || {
            let case = if caseless { Case::Ascii } else { Case::Exact };
            let op = Op::Glob(case.into(), Wildcards::StarMark);
            test(of.again(), op, vec![Term::text(pattern)])
        };
        let pieces = pieces(pattern)?;
        let word = || words::like(&of, &pieces).unwrap_or_else(|| boxed("wildcard", &of, pattern));
        Some(match is {
            Mapped::Value(Ty::Text, _) => kept(),
            Mapped::Words => word(),
            Mapped::Unknown => self.either(field, kept(), word()),
            Mapped::Value(..) | Mapped::Rounded | Mapped::Other => boxed("wildcard", &of, pattern),
        })
    }
}

/// The members of an object, in their order.
fn members(of: &Filter) -> Option<Vec<(&str, &Filter)>> {
    let of = of.as_object()?;
    Some(of.iter().map(|(name, one)| (name.as_str(), one)).collect())
}

/// The one member of an object.
fn only(of: &Filter) -> Option<(&str, &Filter)> {
    match members(of)?.as_slice() {
        [one] => Some(*one),
        _ => None,
    }
}

/// A box of a whole clause.
fn boxed(name: &str, of: &Term, says: &str) -> Predicate {
    let args = vec![of.again(), Term::text(says)];
    Predicate::settle(Predicate::truth(pure(name, args)))
}

/// The texts between the `*` of a pattern. `None` for one with a `?`, which deploy
/// writes only escaped.
fn pieces(pattern: &str) -> Option<Vec<String>> {
    let mut all = vec![String::new()];
    let mut chars = pattern.chars();
    while let Some(c) = chars.next() {
        let c = match c {
            '*' => {
                all.push(String::new());
                continue;
            }
            '?' => return None,
            '\\' => chars.next()?,
            c => c,
        };
        all.last_mut()?.push(c);
    }
    Some(all)
}
