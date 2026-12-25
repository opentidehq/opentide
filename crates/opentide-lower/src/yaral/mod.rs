//! YARA-L 2.0 (Google Security Operations rules and searches), lowered as its
//! profile writes it (`data/catalogs/yaral/mir/`).
//!
//! The module's `main` is the query text: the events section as each event
//! variable's input (absent fields as zero values, repeated fields unnested),
//! the joins between them, `match` as a group, and `condition` as a filter
//! above it. A rule's schedule is not in it.
//!
//! Verus: out of scope (rule 4): it is driven from `rowan` trees; what comes out
//! of it is what `crate::seal` lets through

mod aggs;
mod clauses;
mod compare;
mod exists;
mod expr;
mod fields;
mod funcs;
mod kinds;
mod plans;
mod query;
mod setup;
mod shape;
mod tail;

use std::collections::{BTreeMap, BTreeSet};
use std::sync::LazyLock;

use opentide_core::ByteSpan;
use opentide_parse::ast::AstNode;
use opentide_yaral::ast;
use opentide_yaral::{SyntaxKind as K, SyntaxNode};

use kinds::Typed;
use query::Stage;

use crate::form::{Aggregate, Argument, Boxed, Plan, Term, Why};
use crate::profile::{Profile, Wrong};
use crate::session::{Lowered, Refused, Session};
use crate::words::BoxRows;

/// How deep in an expression a lowering goes. A module may nest 400 deep, and
/// past this a part is a box.
pub(super) const NEST: u32 = 10;

/// The profile, read once.
///
/// # Errors
///
/// What is wrong with its text, which the census test holds to nothing.
pub fn profile() -> Result<&'static Profile, &'static Wrong> {
    static PROFILE: LazyLock<Result<Profile, Wrong>> = LazyLock::new(|| {
        Profile::read(&[
            opentide_dataset::text!("data/catalogs/yaral/mir/profile.toml"),
            opentide_dataset::text!("data/catalogs/yaral/mir/functions.toml"),
        ])
    });
    PROFILE.as_ref()
}

/// Where the parts of an expression are read from.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum Ctx {
    /// Below the joins, on one input.
    Below(usize),
    /// In the `where` of the join that adds an input.
    Where { right: usize },
    /// Above the joins.
    Above,
    /// Above the group: keys, aggregates and outcomes.
    Grouped,
}

/// A placeholder variable of `events`.
#[derive(Debug, Clone, Default)]
pub(super) struct Placeholder {
    /// The inputs that bind it, in the order the query does.
    inputs: Vec<usize>,
    /// Whether a function made it, so that its zero value is not dropped.
    made: bool,
    /// The zero value of what binds it, where a test can name it.
    zero: Option<fields::Zero>,
    /// Its type, once something binds it.
    typed: Option<Typed>,
}

/// One query at work: a rule, a search, or a stage of one.
pub(super) struct Lowering<'a, 'q> {
    session: &'a mut Session<'q>,
    profile: &'static Profile,
    /// Whether it is Search, where comparisons of text may ignore case and
    /// there is no zero filter.
    search: bool,
    inputs: Vec<fields::Input>,
    placeholders: BTreeMap<String, Placeholder>,
    /// The stages before this one.
    stages: &'a BTreeMap<String, Stage>,
    /// The outcome names, and the types of those lowered so far.
    outcomes: BTreeSet<String>,
    defined: BTreeMap<String, Typed>,
    /// The inputs a detection may have no event of.
    optional: BTreeSet<usize>,
    /// What `setup` does to the graph that an input reads.
    setup: Vec<(usize, ast::GraphOperation)>,
    /// Whether the result has a row for each event, with its outcomes, and no
    /// groups.
    rows: bool,
    /// The names `match` groups by.
    keys: BTreeSet<String>,
    /// The aggregates of the outcome being lowered, when it has any.
    aggregating: Option<Vec<Aggregate>>,
    /// How many columns this has named for itself.
    made: usize,
    /// The counts `condition` reads, by the variable counted.
    counts: Vec<(String, Aggregate)>,
    /// The path `any` or `all` is over, and the element that stands for it.
    quantified: Option<(SyntaxNode, Term)>,
}

impl<'a, 'q> Lowering<'a, 'q> {
    fn new(
        session: &'a mut Session<'q>,
        search: bool,
        stages: &'a BTreeMap<String, Stage>,
    ) -> Self {
        let profile = session.profile;
        Self {
            session,
            profile,
            search,
            inputs: Vec::new(),
            placeholders: BTreeMap::new(),
            outcomes: BTreeSet::new(),
            defined: BTreeMap::new(),
            stages,
            optional: BTreeSet::new(),
            setup: Vec::new(),
            rows: false,
            keys: BTreeSet::new(),
            aggregating: None,
            made: 0,
            counts: Vec::new(),
            quantified: None,
        }
    }

    /// The input of an event variable, a table (`%name`) or `""`, the bare
    /// fields.
    pub(super) fn input_named(&self, name: &str) -> Option<usize> {
        self.inputs.iter().position(|i| i.var == name)
    }
}

/// The bytes a node covers.
pub(super) fn span(node: &SyntaxNode) -> ByteSpan {
    let range = node.text_range();
    ByteSpan::new(usize::from(range.start()), usize::from(range.end()))
}

/// The text of a string or raw string literal, where the pages say what each
/// escape of it is.
pub(super) fn decode(kind: K, raw: &str) -> Option<String> {
    let mut read = readings(kind, raw);
    if read.len() > 1 {
        return None;
    }
    read.pop()
}

/// The texts a string literal may be: one, or two where it has an escape that
/// no page has, without its backslash and with it.
pub(super) fn readings(kind: K, raw: &str) -> Vec<String> {
    let inner = raw.len().checked_sub(1).and_then(|end| raw.get(1..end));
    let Some(inner) = inner else {
        return Vec::new();
    };
    match kind {
        K::RAW_STRING => vec![inner.to_owned()],
        K::STRING => {
            let mut short = String::with_capacity(inner.len());
            let mut long = String::with_capacity(inner.len());
            let mut chars = inner.chars();
            while let Some(c) = chars.next() {
                let read = match c {
                    '\\' => match chars.next() {
                        Some('n') => '\n',
                        Some('r') => '\r',
                        Some('t') => '\t',
                        Some(known @ ('"' | '\\')) => known,
                        Some(other) => {
                            long.push('\\');
                            other
                        }
                        None => '\\',
                    },
                    other => other,
                };
                short.push(read);
                long.push(read);
            }
            if short == long {
                vec![short]
            } else {
                vec![short, long]
            }
        }
        _ => Vec::new(),
    }
}

/// The module of a rule or a search.
///
/// # Errors
///
/// When the text does not parse, has no query, or is too long.
pub fn lower(query: &str) -> Result<Lowered, Refused> {
    let Ok(profile) = profile() else {
        return Err(Refused::Empty);
    };
    let (root, error) = opentide_yaral::tree_and_first_error(query);
    if let Some(((start, end), says)) = error {
        return Err(Refused::Syntax(Some(ByteSpan::new(start, end)), says));
    }
    let Some(file) = ast::SourceFile::cast(root) else {
        return Err(Refused::Empty);
    };
    let rules: Vec<ast::RuleDeclaration> = file.rule_declarations().collect();
    let search = file.search_query().filter(|s| {
        s.stages().next().is_some()
            || s.search_events()
                .is_some_and(|e| e.statements().next().is_some())
            || s.sections().next().is_some()
    });
    let mut session = Session::new(profile, query);
    let mut stages: BTreeMap<String, Stage> = BTreeMap::new();
    let main = match (rules.as_slice(), &search) {
        ([], None) => return Err(Refused::Empty),
        ([rule], None) => {
            let parts = query::Parts::of_rule(rule);
            if parts.is_empty() {
                return Err(Refused::Empty);
            }
            query::assemble(&mut Lowering::new(&mut session, false, &stages), &parts).0
        }
        ([], Some(search)) => {
            for stage in search.stages() {
                let Some(name) = stage.stage_name().and_then(|n| n.ident_token()) else {
                    continue;
                };
                let name = name.text().to_owned();
                let parts = query::Parts::of_stage(&stage);
                let mut lowering = Lowering::new(&mut session, true, &stages);
                let (plan, made) = query::assemble(&mut lowering, &parts);
                let at = span(stage.syntax());
                session.stage(at);
                let plan = plan.at(session.place(at), session.via());
                session.plan(&format!("stage::{name}"), plan, false);
                stages.insert(name, made);
            }
            let parts = query::Parts::of_search(search);
            if parts.is_empty() {
                return Err(Refused::Empty);
            }
            query::assemble(&mut Lowering::new(&mut session, true, &stages), &parts).0
        }
        // Several rules, or a rule with a search beside it, are not one query.
        _ => {
            let at = ByteSpan::new(0, query.len());
            let of = Boxed::new(
                "yaral",
                Why::Unsupported,
                vec![Argument::Of(Term::text(query))],
            );
            Plan::boxed(of, Vec::new(), BoxRows::Any).at(at, &[])
        }
    };
    session.finish_boxing(main)
}
