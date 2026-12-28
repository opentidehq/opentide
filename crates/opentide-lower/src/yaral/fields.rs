//! What a field path reads: its type in the UDM catalogue, so that an absent
//! field has the zero value of that type, and each event variable's input,
//! the source with those values and its repeated fields unnested.
//!
//! Verus: pending #5246

use std::collections::BTreeSet;

use opentide_core::ByteSpan;
use opentide_yaral::catalog::{TypeKind, Udm};
use vstd::prelude::*;

use super::named::Names;
/// A step as the query writes it: `.name`, `["k"]` or `[0]`.
pub(super) use opentide_yaral::reading::Step as Raw;

use crate::form::{Constant, Plan, Predicate, Term};
use crate::profile::Profile;
use crate::words::{DropKeep, Maps, Truth};

/// One step of a path.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) enum Step {
    /// `.name`. `repeated` is what the catalogue says, unless an index or a
    /// label key already picked one element.
    Field { name: String, repeated: bool },
    /// `[0]`.
    Index(i64),
    /// `["k"]` on a list of labels: the value of the entry with that key.
    Label(String),
    /// `["k"]` on a map.
    Key(String),
}

/// What a path reads when the event does not have it.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub(super) enum Zero {
    Text,
    Int,
    Real,
    Bool,
    /// An enum's first value, which says that it is unspecified or unknown. All
    /// its values are here.
    Enum(&'static [String]),
    /// An enum none of whose values on the page has the number 0. The value
    /// stays missing, which like that value is none of the listed ones.
    EnumOpen(&'static [String]),
    /// A message, such as a whole `principal`: left as it is.
    Message,
    /// The catalogue does not have the field.
    Open,
}

impl Zero {
    pub(super) fn term(&self, profile: &Profile) -> Option<Term> {
        Some(match self {
            Self::Text => Term::text(""),
            Self::Int => Term::constant(Constant::Int(0)),
            Self::Real => Term::constant(Constant::Real(0.0)),
            Self::Bool => Term::constant(Constant::Bool(false)),
            Self::Enum(names) => Term::text(names.first().map_or("", String::as_str)),
            Self::Open => Term::any(&profile.unknown("uncatalogued_type")),
            Self::Message | Self::EnumOpen(_) => return None,
        })
    }
}

/// A path as the query writes it, typed.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone)]
pub(super) struct Path {
    pub steps: Vec<Step>,
    pub zero: Zero,
    /// Whether the last field is a repeated one, not yet indexed.
    pub list: bool,
}

impl Path {
    /// Whether a field of it is a repeated one, of which no element is picked.
    pub(super) fn repeats(&self) -> bool {
        let repeated = |s: &Step| matches!(s, Step::Field { repeated: true, .. });
        self.steps.iter().any(repeated)
    }
}

/// The data source a path starts with, if it names one.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum Root {
    Event,
    Entity,
    Detection,
}

/// Which root a path reads, and the path below it.
pub(super) fn root_of(raw: &[Raw]) -> (Root, &[Raw]) {
    match raw.first() {
        Some(Raw::Name(n)) if n == "udm" && raw.len() > 1 => {
            (Root::Event, raw.get(1..).unwrap_or_default())
        }
        Some(Raw::Name(n)) if n == "graph" && raw.len() > 1 => {
            (Root::Entity, raw.get(1..).unwrap_or_default())
        }
        Some(Raw::Name(n)) if n == "detection" && raw.len() > 1 => {
            (Root::Detection, raw.get(1..).unwrap_or_default())
        }
        _ => (Root::Event, raw),
    }
}

/// The catalogue's types along a path.
// unproved(pending #5246)
pub(super) fn walk(root: Root, raw: &[Raw]) -> Path {
    let udm = Udm::cached();
    let (message, _) = udm.root_for(match root {
        Root::Event => "udm",
        Root::Entity => "graph",
        Root::Detection => "detection",
    });
    let mut current = Some(TypeKind::Message(message));
    let mut steps: Vec<Step> = Vec::new();
    // Whether the value read is free text: a key of a map or of a label.
    let mut mapped = false;
    for step in raw {
        match step {
            Raw::Name(name) => {
                mapped = false;
                let field = match current {
                    Some(TypeKind::Message(m)) => m.fields.iter().find(|f| f.name == *name),
                    _ => None,
                };
                let repeated = field.is_some_and(|f| f.repeated);
                steps.push(Step::Field {
                    name: name.clone(),
                    repeated,
                });
                current = field.map(|f| udm.kind_of(f));
            }
            Raw::Key(key) => {
                let label = match current {
                    Some(TypeKind::Message(m))
                        if m.fields.iter().any(|f| f.name == "key")
                            && matches!(steps.last(), Some(Step::Field { repeated: true, .. })) =>
                    {
                        m.fields.iter().find(|f| f.name == "value")
                    }
                    _ => None,
                };
                if let Some(value) = label {
                    consume(&mut steps);
                    steps.push(Step::Label(key.clone()));
                    current = Some(udm.kind_of(value));
                } else {
                    steps.push(Step::Key(key.clone()));
                    current = None;
                }
                // A map access gives the first value of its key in all the
                // entries, so no list above it is unnested.
                for step in &mut steps {
                    if let Step::Field { repeated, .. } = step {
                        *repeated = false;
                    }
                }
                mapped = true;
            }
            Raw::Number(n) => {
                consume(&mut steps);
                steps.push(Step::Index(*n));
            }
        }
    }
    let list = matches!(steps.last(), Some(Step::Field { repeated: true, .. }));
    let zero = match current {
        _ if mapped => Zero::Text,
        Some(TypeKind::Scalar("bool")) => Zero::Bool,
        Some(TypeKind::Scalar("double" | "float")) => Zero::Real,
        Some(TypeKind::Scalar("string" | "bytes")) => Zero::Text,
        Some(TypeKind::Scalar(_)) => Zero::Int,
        Some(TypeKind::Enum(_, values)) => match values.first() {
            Some(first) if first.contains("UNSPECIFIED") || first.contains("UNKNOWN") => {
                Zero::Enum(values)
            }
            _ => Zero::EnumOpen(values),
        },
        Some(TypeKind::Message(_)) => Zero::Message,
        Some(TypeKind::Free) | None => Zero::Open,
    };
    Path { steps, zero, list }
}

/// The last field's elements are picked one of: it is no longer unnested.
fn consume(steps: &mut [Step]) {
    if let Some(Step::Field { repeated, .. }) = steps.last_mut() {
        *repeated = false;
    }
}

/// The path as a column's name, a different one for each path: a key's `"` and
/// `\` are escaped.
pub(super) fn written(steps: &[Step]) -> String {
    let mut out = String::new();
    for step in steps {
        match step {
            Step::Field { name, .. } => {
                if !out.is_empty() {
                    out.push('.');
                }
                out.push_str(name);
            }
            Step::Index(n) => {
                out.push('[');
                out.push_str(&n.to_string());
                out.push(']');
            }
            Step::Label(key) | Step::Key(key) => {
                out.push_str("[\"");
                for c in key.chars() {
                    if matches!(c, '"' | '\\') {
                        out.push('\\');
                    }
                    out.push(c);
                }
                out.push_str("\"]");
            }
        }
    }
    out
}

/// A column's name up to its first key, without the places in it: the path of
/// the map or the repeated field that it is a part of.
pub(super) fn without_places(name: &str) -> String {
    let path = name.split("[\"").next().unwrap_or_default();
    let mut names = path.split('[');
    let mut out = names.next().unwrap_or_default().to_owned();
    for rest in names {
        out.push_str(rest.split_once(']').map_or("", |(_, after)| after));
    }
    out
}

fn call(name: &str, args: Vec<Term>) -> Term {
    Term::call(name, args)
}

fn empty_list() -> Term {
    call("list", Vec::new())
}

/// `get`, one step at a time.
fn step_into(base: Term, step: &Step, at: ByteSpan) -> Term {
    let got = |base: Term, key: Term| call("get", vec![base, key]).at(at, &[]);
    match step {
        Step::Field { name, .. } => got(base, Term::text(name)),
        // As a list: a column with one message is that message, of which `get`
        // of a number would read a key.
        Step::Index(n) => {
            let all = call("list_concat", vec![base]).at(at, &[]);
            got(all, Term::constant(Constant::Int(*n)))
        }
        // "Map access refers to multiple values" under a repeated field, and
        // "will deterministic return the first value".
        Step::Key(key) => {
            let all = call("list_concat", vec![got(base, Term::text(key))]).at(at, &[]);
            got(all, Term::constant(Constant::Int(0)))
        }
        Step::Label(key) => {
            let entry = Term::element("$label");
            let is_key = Predicate::test(
                got(entry, Term::text("key")),
                crate::form::Op::Eq(None),
                vec![Term::text(key)],
                Truth::False,
            )
            .at(at, &[]);
            let entries = call("list_filter", vec![base])
                .with("as", "$label")
                .with("where", is_key)
                .at(at, &[]);
            got(
                got(entries, Term::text("value")),
                Term::constant(Constant::Int(0)),
            )
        }
    }
}

/// The value of `steps` read from a column that holds an element, or from the
/// event's own columns.
fn value_of(element: Option<&str>, steps: &[Step], at: ByteSpan) -> Term {
    let plain = steps
        .iter()
        .take_while(|s| matches!(s, Step::Field { .. }))
        .count();
    let (head, tail) = steps.split_at(plain);
    let name = written(head);
    let column = match element {
        Some(element) if name.is_empty() => element.to_owned(),
        Some(element) => format!("{element}.{name}"),
        None => name,
    };
    let mut value = Term::field(&column, None).at(at, &[]);
    for step in tail {
        value = step_into(value, step, at);
    }
    value
}

/// Where an input's rows come from.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) enum Source {
    Events,
    /// The entity graph, a table whose rows hold for an interval.
    Graph,
    Detections,
    /// A data table, by its name.
    Table(String),
    /// A named stage of a multi-stage query.
    Stage(String),
}

/// The columns set before the unnesting at one depth, and the list columns
/// unnested after them.
type Level = (Vec<(String, Term)>, Vec<(String, String)>);

/// The columns of one event variable, and how its source gets them.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
pub(super) struct Input {
    pub var: String,
    /// What its columns are named by above a join. A bare field has no variable.
    pub shown: String,
    pub source: Source,
    /// Where the query first names it.
    pub at: ByteSpan,
    /// What is set and unnested at each depth.
    depths: Vec<Level>,
    /// The paths the reference has to carry.
    pub table: Names,
    /// The columns with a zero value, and that value.
    pub zeros: Vec<(String, Term)>,
}

/// The repeated levels of a path read under `any` or `all`.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
pub(super) struct Quantified {
    /// Each level's list, and the name of its element.
    pub levels: Vec<(Term, String)>,
    pub leaf: Term,
    pub zero: Zero,
}

impl Input {
    pub(super) fn new(var: &str, source: Source, at: ByteSpan) -> Self {
        Self {
            var: var.to_owned(),
            shown: if var.is_empty() { "events" } else { var }.to_owned(),
            source,
            at,
            depths: vec![(Vec::new(), Vec::new())],
            table: Names::default(),
            zeros: Vec::new(),
        }
    }

    fn set(&mut self, depth: usize, name: &str, term: Term) {
        while self.depths.len() <= depth {
            self.depths.push((Vec::new(), Vec::new()));
        }
        // The first term of a name at a depth stays.
        if let Some((set, _)) = self.depths.get_mut(depth)
            && !set.iter().any(|(n, _)| n == name)
        {
            set.push((name.to_owned(), term));
        }
    }

    fn unnest(&mut self, depth: usize, list: &str, element: &str) {
        while self.depths.len() <= depth {
            self.depths.push((Vec::new(), Vec::new()));
        }
        if let Some((_, lists)) = self.depths.get_mut(depth)
            && !lists.iter().any(|(l, _)| l == list)
        {
            lists.push((list.to_owned(), element.to_owned()));
        }
    }

    /// A column of this input, once the zero values and the unnesting of
    /// `path` are in place. `whole` keeps the last field's list as one value.
    pub(super) fn read(
        &mut self,
        profile: &Profile,
        path: &Path,
        whole: bool,
        at: ByteSpan,
    ) -> String {
        let mut element: Option<String> = None;
        let (mut depth, mut from) = (0, 0);
        let last = path.steps.len().saturating_sub(1);
        for (i, step) in path.steps.iter().enumerate() {
            let Step::Field { repeated: true, .. } = step else {
                continue;
            };
            if whole && i == last {
                break;
            }
            let shown = written(path.steps.get(..=i).unwrap_or_default());
            let column = if element.is_none() {
                shown.clone()
            } else {
                format!("$list.{shown}")
            };
            let value = value_of(
                element.as_deref(),
                path.steps.get(from..=i).unwrap_or_default(),
                at,
            );
            let value = call("coalesce", vec![value, empty_list()]).at(at, &[]);
            self.set(depth, &column, value);
            let made = format!("$element.{shown}");
            self.unnest(depth, &column, &made);
            element = Some(made);
            depth += 1;
            from = i + 1;
        }
        let rest = path.steps.get(from..).unwrap_or_default();
        let (name, value) = match &element {
            Some(element) if rest.is_empty() => {
                (element.clone(), Term::field(element, None).at(at, &[]))
            }
            element => {
                let shown = written(&path.steps);
                (shown, value_of(element.as_deref(), rest, at))
            }
        };
        // A data table is not the UDM schema: its rows have their columns, so
        // nothing is filled in.
        let zero = if matches!(self.source, Source::Table(_)) {
            None
        } else if whole && path.list {
            Some(empty_list())
        } else {
            path.zero.term(profile)
        };
        let value = match zero {
            Some(zero) => {
                self.zeros.push((name.clone(), zero.again()));
                call("coalesce", vec![value, zero]).at(at, &[])
            }
            None => value,
        };
        self.set(depth, &name, value);
        name
    }

    /// The column of a map or a repeated field in the event itself, before
    /// anything is unnested: of a field below a repeated one, all its values.
    /// A map that is not there is left as it is.
    pub(super) fn whole(&mut self, path: &Path, at: ByteSpan) -> String {
        let name = format!("$whole.{}", written(&path.steps));
        let mut value = value_of(None, &path.steps, at);
        if path.repeats() {
            value = call("coalesce", vec![value, empty_list()]).at(at, &[]);
        }
        self.set(0, &name, value);
        name
    }

    /// The column that has each value of several fields in a copy of the event
    /// of its own: `group(principal.ip, target.ip)`.
    pub(super) fn gathered(&mut self, profile: &Profile, of: &[Path], at: ByteSpan) -> String {
        let lists = of
            .iter()
            .map(|path| {
                let value = value_of(None, &path.steps, at);
                if path.repeats() {
                    return call("coalesce", vec![value, empty_list()]).at(at, &[]);
                }
                let value = match path.zero.term(profile) {
                    Some(zero) => call("coalesce", vec![value, zero]).at(at, &[]),
                    None => value,
                };
                call("list", vec![value]).at(at, &[])
            })
            .collect();
        let shown: Vec<String> = of.iter().map(|path| written(&path.steps)).collect();
        let shown = format!("group({})", shown.join(", "));
        let (list, element) = (format!("$list.{shown}"), format!("$element.{shown}"));
        let all = call("list_concat", lists).at(at, &[]);
        let once = call("list_distinct", vec![all.again()]).at(at, &[]);
        let all = Term::open(&profile.unknown("group_twice"), all, once).at(at, &[]);
        self.set(0, &list, all);
        self.unnest(0, &list, &element);
        let value = Term::field(&element, None).at(at, &[]);
        let zero = of.first().and_then(|path| path.zero.term(profile));
        if let Some(zero) = zero {
            self.zeros.push((element.clone(), zero.again()));
            self.set(1, &element, call("coalesce", vec![value, zero]).at(at, &[]));
        }
        element
    }

    /// The lists and the value that `any` or `all` of a path looks at, over
    /// the event's own lists.
    pub(super) fn quantified(
        &mut self,
        profile: &Profile,
        path: &Path,
        at: ByteSpan,
    ) -> Quantified {
        let mut parts: Vec<&[Step]> = Vec::new();
        let mut from = 0;
        for (i, step) in path.steps.iter().enumerate() {
            if let Step::Field { repeated: true, .. } = step {
                parts.push(path.steps.get(from..=i).unwrap_or_default());
                from = i + 1;
            }
        }
        let rest = path.steps.get(from..).unwrap_or_default();
        let mut levels: Vec<(Term, String)> = Vec::new();
        for (n, part) in parts.iter().enumerate() {
            let list = if n == 0 {
                let shown = written(part);
                let value = call("coalesce", vec![value_of(None, part, at), empty_list()]);
                self.zeros.push((shown.clone(), empty_list()));
                self.set(0, &shown, value.at(at, &[]));
                Term::field(&shown, None)
            } else {
                let mut value = Term::element(&format!("$m{n}"));
                for step in *part {
                    value = step_into(value, step, at);
                }
                call("coalesce", vec![value, empty_list()])
            };
            levels.push((list.at(at, &[]), format!("$m{}", n + 1)));
        }
        let mut leaf = match levels.last() {
            Some((_, name)) => Term::element(name),
            None => Term::field(&written(&path.steps), None),
        }
        .at(at, &[]);
        for step in rest {
            leaf = step_into(leaf, step, at);
        }
        if let (false, Some(zero)) = (rest.is_empty(), path.zero.term(profile)) {
            leaf = call("coalesce", vec![leaf, zero]).at(at, &[]);
        }
        Quantified {
            levels,
            leaf,
            zero: path.zero.clone(),
        }
    }

    /// The source with its zero values and its unnesting, over `from`.
    ///
    /// An event with no element stays: the page's copies of an event include
    /// the one whose second `about` has no `ip`, with "" for it.
    pub(super) fn plan(&self, from: Plan, at: ByteSpan) -> Plan {
        let mut plan = from;
        for (set, lists) in &self.depths {
            if !set.is_empty() {
                let set = set.iter().map(|(n, t)| (n.clone(), t.again())).collect();
                plan = plan.map(set).at(at, &[]);
            }
            for (list, element) in lists {
                plan = plan
                    .expand(
                        vec![(list.clone(), element.clone())],
                        DropKeep::Keep,
                        DropKeep::Keep,
                        Maps::One,
                    )
                    .at(at, &[]);
            }
        }
        plan
    }

    /// The columns this input made, which a join has to carry.
    pub(super) fn columns(&self) -> Vec<String> {
        let mut out = Vec::new();
        let mut seen = BTreeSet::new();
        for (set, _) in &self.depths {
            for (name, _) in set {
                if seen.insert(name) {
                    out.push(name.clone());
                }
            }
        }
        out
    }

    /// Whether any repeated field is unnested, so that one event may give
    /// several rows.
    pub(super) fn unnests(&self) -> bool {
        self.depths.iter().any(|(_, lists)| !lists.is_empty())
    }
}
