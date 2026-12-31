//! `GROK`, and the commands that are boxes.
//!
//! Verus: pending #5242

use opentide_core::ByteSpan;
use opentide_esql::reading::{self, Command, Grok, Other};

use super::expr::{Column, Env, Lower, Stands, in_32_bits, pure, some_of_it};
use super::sorted::Pipe;
use super::value::{Ty, grok, stored};
use crate::form::{Argument, Boxed, Constant, Plan, Term, Why};
use crate::profile::Lowers;
use crate::words::{BoxRows, Case, Dialect};

/// The columns that `IP_LOCATION`, without options, sets under its target.
const PLACE: &[&str] = &[
    "country_iso_code",
    "country_name",
    "continent_name",
    "region_iso_code",
    "region_name",
    "city_name",
    "location",
];

/// The columns that `URI_PARTS` sets under its target.
const URI: &[&str] = &[
    "domain",
    "fragment",
    "path",
    "extension",
    "port",
    "query",
    "scheme",
    "user_info",
    "username",
    "password",
];

/// The columns that `REGISTERED_DOMAIN` sets under its target.
const DOMAIN: &[&str] = &[
    "domain",
    "registered_domain",
    "top_level_domain",
    "subdomain",
];

/// The columns that `USER_AGENT`, without options, sets under its target.
const AGENT: &[&str] = &[
    "name",
    "version",
    "os.name",
    "os.version",
    "os.full",
    "device.name",
];

impl Lower<'_> {
    /// `GROK` with one pattern.
    // unproved(pending #5242)
    pub(super) fn grok(&mut self, plan: Plan, at: ByteSpan, command: &Grok) -> Plan {
        let pattern = self.string(&command.pattern).unwrap_or_default();
        let Some(read) = grok(&pattern) else {
            let first = if command.is_value {
                self.value(&command.of, Stands::default()).term
            } else {
                Term::text(&self.of(command.of.outer))
            };
            let pattern = self.value(&command.pattern, Stands::default()).term;
            let args = vec![Argument::Of(first), Argument::Of(pattern)];
            let sets = command.sets.clone();
            return self.boxed_stage(at, "grok", args, BoxRows::Each, vec![plan], sets);
        };
        let of = self.value(&command.of, Stands::default());
        let mut set = Vec::new();
        for group in read.groups {
            let found = Term::call("capture", vec![of.term.again()])
                .with("pattern", read.pattern.as_str())
                .with("dialect", Dialect::Oniguruma)
                .with("case", Case::Exact)
                .with("group", group.inner.as_str())
                .with("lists", "each");
            let as_number = |found: Term, each: Term| {
                let each = Term::call("list_map", vec![found])
                    .with("as", "v")
                    .with("do", each);
                if of.one {
                    Term::call("get", vec![each, Term::constant(Constant::Int(0))])
                } else {
                    each
                }
            };
            let (term, ty) = match group.to {
                None => (found, Ty::Text),
                Some("int") => {
                    let number = Term::call("cast", vec![Term::element("v")])
                        .with("to", "int")
                        .with("fraction", "missing");
                    let each = Term::choose(vec![(in_32_bits(&number), number)], None);
                    (as_number(found, each), Ty::Int)
                }
                // Of 32 bits, which a module has no number for.
                Some(_) => {
                    let each =
                        Term::boxed(pure("to a number of 32 bits", vec![Term::element("v")]));
                    (as_number(found, each), Ty::Double)
                }
            };
            let term = if of.one { term } else { stats_list(term, ty) };
            let column = Column::made(&group.column, ty, of.one);
            self.env.columns.insert(group.column.clone(), column);
            set.push((stored(&group.column), term));
        }
        plan.map(set)
    }

    /// The commands that are boxes, with the columns each sets.
    // unproved(pending #5242)
    pub(super) fn other(&mut self, plan: Plan, at: ByteSpan, of: &Other, pipe: &mut Pipe) -> Plan {
        let under_target = |columns: &[&str]| {
            let target = of.target.as_ref()?;
            Some(
                columns
                    .iter()
                    .map(|c| format!("{target}.{c}"))
                    .collect::<Vec<_>>(),
            )
        };
        let sets = match of.kind {
            Command::IpLocation if !of.has_options => under_target(PLACE),
            Command::UriParts => under_target(URI),
            Command::RegisteredDomain => under_target(DOMAIN),
            Command::UserAgent if !of.has_options => under_target(AGENT),
            Command::Completion => match (of.is_assigned, &of.target) {
                (true, target) => target.clone().map(|t| vec![t]),
                (false, _) => Some(vec!["completion".to_owned()]),
            },
            Command::Enrich | Command::Dissect => of.sets.clone(),
            Command::ChangePoint if !of.has_as => {
                Some(vec!["type".to_owned(), "pvalue".to_owned()])
            }
            Command::Sample => Some(Vec::new()),
            _ => None,
        };
        let rows = match of.kind {
            Command::Sample => BoxRows::Some,
            Command::Else => BoxRows::Any,
            _ => BoxRows::Each,
        };
        // These leave the other columns and the order as they are.
        if matches!(of.kind, Command::Else) {
            pipe.most = None;
            pipe.order.clear();
            self.carried.clear();
            self.env = Env {
                open: true,
                ..Env::default()
            };
        }
        let args = self.given(&of.parts);
        self.boxed_stage(at, &of.name, args, rows, vec![plan], sets)
    }

    /// Commands that are not read, as a box of their text.
    // unproved(pending #5242)
    pub(super) fn unread(&mut self, at: ByteSpan, inputs: Vec<Plan>) -> Plan {
        let text = self.of(at);
        self.boxed_stage(at, &text, Vec::new(), BoxRows::Any, inputs, None)
    }

    /// Parts of a command as the arguments of a box.
    // unproved(pending #5242)
    pub(super) fn given(&mut self, parts: &[reading::Given]) -> Vec<Argument> {
        parts
            .iter()
            .map(|part| {
                Argument::Of(match part {
                    reading::Given::Value(of) => self.value(of, Stands::default()).term,
                    reading::Given::Text(at) => Term::text(&self.of(*at)),
                })
            })
            .collect()
    }

    /// The texts of parts of a command as the arguments of a box.
    // unproved(pending #5242)
    pub(super) fn texts(&self, parts: impl Iterator<Item = ByteSpan>) -> Vec<Argument> {
        parts
            .map(|at| Argument::Of(Term::text(&self.of(at))))
            .collect()
    }

    /// A stage as a box, with what its row says of it and the columns it sets.
    // unproved(pending #5242)
    pub(super) fn boxed_stage(
        &mut self,
        at: ByteSpan,
        called: &str,
        args: Vec<Argument>,
        rows: BoxRows,
        inputs: Vec<Plan>,
        sets: Option<Vec<String>>,
    ) -> Plan {
        let row = self.s.profile.row("command", called);
        let name = called.to_ascii_uppercase();
        let of = match row.map(|row| &row.lowers) {
            Some(Lowers::Box(says)) => says.of(&name, args),
            _ => Boxed::new(&name, Why::Unsupported, args),
        };
        let place = self.s.place(at);
        let made = Plan::boxed(of, inputs, rows).at(place, self.s.via());
        let Some(sets) = sets else { return made };
        for name in &sets {
            let column = Column::made(name, Ty::Unknown, false);
            self.env.columns.insert(name.clone(), column);
        }
        made.sets(sets.iter().map(|name| stored(name)).collect())
    }
}

pub(super) fn stats_list(of: Term, ty: Ty) -> Term {
    some_of_it(of, ty).term
}
