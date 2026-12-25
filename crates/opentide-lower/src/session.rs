//! One lowering at work: the draft a language's code fills in, and what of the
//! query it has to account for.
//!
//! Verus: out of scope (rule 4): it is driven from `rowan` trees; what comes out
//! of it is what `crate::seal` lets through

use std::fmt;

use opentide_core::ByteSpan;
use opentide_mir::{Checked, Kind as Is, Problem};

use crate::alert::Alert;
use crate::form::{Argument, Boxed, Json, Limit, Plan, Value, Via, Why, copy, list, object, text};
use crate::mend::mended;
use crate::profile::Profile;
use crate::seal::{Broken, Connective, Guide, Outline, Shape, seal};
use crate::words::BoxRows;

/// How deep a plan may nest before the rest of it gets a plan of its own. A
/// module may nest 64 deep, and an expression needs most of that.
const DEEP: usize = 16;

/// What a lowering leaves out of its module, and why that changes no alert.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LeftOut {
    /// Where the query writes it.
    pub at: ByteSpan,
    /// Why it is not in the module.
    pub because: &'static str,
}

/// A query as a module.
pub struct Lowered {
    /// The module, well formed.
    pub module: Checked,
    /// What it does not have of the query.
    pub left_out: Vec<LeftOut>,
    /// Why the whole query is one box, where it is: a lowering whose draft
    /// did not keep the query, which is a bug here and never the query's.
    pub gave_up: Option<String>,
    /// What each stage broke that is a box because a module can't say it: a
    /// column without a name, say. The box has the stage's text, so nothing is
    /// lost. No query of a real corpus has one.
    pub mended: Vec<String>,
}

impl Lowered {
    /// The module with the rule around the query, checked again.
    ///
    /// # Errors
    ///
    /// Why the module cannot say it.
    pub fn with_alert(&self, alert: Alert) -> Result<Checked, String> {
        let mut draft = opentide_mir::read_text(&self.module.write())
            .map_err(|at| format!("the module does not read back at {at}"))?;
        if let Is::Object(members) = &mut draft.kind {
            let json = alert.json();
            match members.iter_mut().find(|(name, _)| name == "alert") {
                Some((_, of)) => *of = json,
                None => members.push(("alert".to_owned(), json)),
            }
        }
        Checked::of(draft).map_err(|problems| {
            problems.first().map_or_else(
                || "it is not well formed".to_owned(),
                |one| match &one.name {
                    Some(name) => format!("{}: {name}", one.says),
                    None => one.says.to_owned(),
                },
            )
        })
    }
}

/// Why a query has no module.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Refused {
    /// The language's parser does not read it: where it stops, and what it says.
    Syntax(Option<ByteSpan>, String),
    /// It has no query: a comment, or definitions alone.
    Empty,
    /// It is longer than a module can say places in.
    Long,
}

impl fmt::Display for Refused {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Syntax(_, says) => write!(f, "the query does not parse: {says}"),
            Self::Empty => f.write_str("the text has no query"),
            Self::Long => f.write_str("the query is too long"),
        }
    }
}
impl std::error::Error for Refused {}

/// A lowering at work.
pub struct Session<'q> {
    /// The profile it follows.
    pub profile: &'static Profile,
    text: &'q str,
    plans: Vec<(String, Json)>,
    once: Vec<String>,
    context: Vec<String>,
    bounds: Vec<Json>,
    tokenizers: Vec<(String, String)>,
    left_out: Vec<LeftOut>,
    alert: Option<Alert>,
    outline: Outline,
    via: Vec<Via>,
    outside: Vec<Option<ByteSpan>>,
    parts: usize,
}

/// The expansions a [`Session::step_out`] set aside.
#[must_use]
pub struct Expansions {
    via: Vec<Via>,
    outside: Vec<Option<ByteSpan>>,
}

impl<'q> Session<'q> {
    /// One for a query.
    #[must_use]
    pub fn new(profile: &'static Profile, text: &'q str) -> Self {
        Self {
            profile,
            text,
            plans: Vec::new(),
            once: Vec::new(),
            context: Vec::new(),
            bounds: Vec::new(),
            tokenizers: Vec::new(),
            left_out: Vec::new(),
            alert: None,
            outline: Outline::default(),
            via: Vec::new(),
            outside: Vec::new(),
            parts: 0,
        }
    }

    /// Where a part is, for its `at`: where the query writes it, or, inside a
    /// definition that the query's text does not hold, where the query calls it.
    #[must_use]
    pub fn place(&self, at: ByteSpan) -> ByteSpan {
        self.outside().unwrap_or(at)
    }

    /// What the query writes at a place.
    #[must_use]
    pub fn written(&self, at: ByteSpan) -> &'q str {
        self.text.get(at.start..at.end).unwrap_or_default()
    }

    /// The expansions a part is in, outermost first.
    #[must_use]
    pub fn via(&self) -> &[Via] {
        &self.via
    }

    /// What is made from here to [`Self::leave`] is what a name stands for.
    /// `definition` is `query`, or the name the context gives where the
    /// definition is from.
    pub fn enter(&mut self, name: &str, call: ByteSpan, definition: &str) {
        self.via.push(Via {
            name: name.to_owned(),
            at: Some(self.place(call)),
            definition: definition.to_owned(),
        });
        self.outside.push(match self.outside() {
            Some(at) => Some(at),
            None if definition == "query" => None,
            None => Some(call),
        });
    }

    /// The end of what the last [`Self::enter`] began.
    pub fn leave(&mut self) {
        self.via.pop();
        self.outside.pop();
    }

    /// What is made from here to [`Self::step_in`] is in the first `depth` of
    /// these expansions only: a definition that several places read is made at
    /// the first of them, and is not that place's.
    pub fn step_out(&mut self, depth: usize) -> Expansions {
        let depth = depth.min(self.via.len());
        Expansions {
            via: self.via.split_off(depth),
            outside: self.outside.split_off(depth),
        }
    }

    /// The end of what [`Self::step_out`] began.
    pub fn step_in(&mut self, kept: Expansions) {
        self.via.extend(kept.via);
        self.outside.extend(kept.outside);
    }

    fn outside(&self) -> Option<ByteSpan> {
        self.outside.last().copied().flatten()
    }

    /// How deep in expansions this is.
    #[must_use]
    pub fn expansions(&self) -> usize {
        self.via.len()
    }

    /// The query has a connective, over these parts. Said from the tree, before
    /// anything is made of it.
    pub fn connective(&mut self, at: ByteSpan, what: Connective, of: &[ByteSpan]) {
        self.outline.shapes.push(Shape {
            at: (at.start, at.end),
            what,
            of: of.iter().map(|at| (at.start, at.end)).collect(),
        });
    }

    /// The query has a stage. Said from the tree too.
    pub fn stage(&mut self, at: ByteSpan) {
        self.outline.stages.push((at.start, at.end));
    }

    /// A part of the query that its module does not have, and why.
    pub fn leave_out(&mut self, at: ByteSpan, because: &'static str) {
        if self.outside().is_some() {
            return;
        }
        let one = LeftOut { at, because };
        if !self.left_out.contains(&one) {
            self.outline.aside.push((at.start, at.end));
            self.left_out.push(one);
        }
    }

    /// The lowering read something of the context: `column_type::T.Account`.
    pub fn used(&mut self, name: String) {
        if !self.context.contains(&name) {
            self.context.push(name);
        }
    }

    /// A limit that no node can state.
    pub fn bound(&mut self, name: &str, max: Limit<u32>, reason: &str) {
        self.bounds.push(object(vec![
            ("name", text(name)),
            ("max", max.json()),
            ("reason", text(reason)),
        ]));
    }

    /// What this language calls a word, by a name of its own.
    pub fn tokenizer(&mut self, name: &str, pattern: &str) {
        if !self.tokenizers.iter().any(|(n, _)| n == name) {
            self.tokenizers.push((name.to_owned(), pattern.to_owned()));
        }
    }

    /// A plan with a name, which others refer to. `once` says that it is
    /// evaluated once, however many do.
    pub fn plan(&mut self, name: &str, plan: Plan, once: bool) -> Plan {
        self.plans.push((name.to_owned(), plan.json()));
        if once {
            self.once.push(name.to_owned());
        }
        Plan::named(name)
    }

    /// Whether a plan has this name.
    #[must_use]
    pub fn has_plan(&self, name: &str) -> bool {
        self.plans.iter().any(|(n, _)| n == name)
    }

    /// The same plan, or, when it nests too deep for more, a reference to it as
    /// one with a name. Called after each stage.
    pub fn eased(&mut self, plan: Plan) -> Plan {
        if inputs(plan.draft()) < DEEP {
            return plan;
        }
        self.parts += 1;
        let name = format!("part::{}", self.parts);
        self.plan(&name, plan, false)
    }

    /// The rule around the query: when it runs, and what its rows raise. A query
    /// of its own has none.
    pub fn alert(&mut self, alert: Alert) {
        self.alert = Some(alert);
    }

    /// The module, checked against the query.
    ///
    /// # Errors
    ///
    /// When the text is too long to say places in.
    pub fn finish(self, main: Plan) -> Result<Lowered, Refused> {
        let mut plans = self.plans;
        plans.push(("main".to_owned(), main.json()));
        let mut of = vec![
            ("mir", text("1.0")),
            ("language", text(&self.profile.language)),
            ("profile", text(&self.profile.name)),
            (
                "plans",
                Json {
                    at: 0,
                    kind: Is::Object(plans),
                },
            ),
            (
                "alert",
                self.alert.map_or(
                    Json {
                        at: 0,
                        kind: Is::Null,
                    },
                    Value::json,
                ),
            ),
        ];
        let names = |of: &[String]| list(of.iter().map(|n| text(n)).collect());
        if !self.once.is_empty() {
            of.push(("once", names(&self.once)));
        }
        if !self.context.is_empty() {
            of.push(("context", names(&self.context)));
        }
        if !self.bounds.is_empty() {
            of.push(("bounds", list(self.bounds)));
        }
        if !self.tokenizers.is_empty() {
            let all = self.tokenizers.iter().map(|(n, p)| (n.as_str(), text(p)));
            of.push(("tokenizers", object(all.collect())));
        }
        let draft = object(of);
        let guide = Guide::of(&draft, &self.outline);
        let kept = copy(&draft);
        let len = self.text.len();
        let broken = match seal(draft, &self.outline, &guide, len) {
            Ok(module) => {
                return Ok(Lowered {
                    module,
                    left_out: self.left_out,
                    gave_up: None,
                    mended: Vec::new(),
                });
            }
            Err(broken) => broken,
        };
        // A part that got lost is a bug here, and a box would hide it. A stage
        // that a module can't say is the query's. One that nests too deep for a
        // module counts as outside the text too.
        if matches!(broken, Broken::Form(_) | Broken::Span)
            && let Some((draft, mended)) = mended(&kept, &self.profile.language, self.text)
        {
            let guide = Guide::of(&draft, &self.outline);
            if let Ok(module) = seal(draft, &self.outline, &guide, len) {
                return Ok(Lowered {
                    module,
                    left_out: self.left_out,
                    gave_up: None,
                    mended,
                });
            }
        }
        whole(self.profile, self.text, said(&broken, self.text))
    }
}

/// How many plans nest in each other, by the inputs of nodes.
fn inputs(plan: &Json) -> usize {
    let mut deep = 0;
    let mut level = vec![plan];
    while !level.is_empty() && deep < DEEP {
        deep += 1;
        level = level
            .into_iter()
            .filter_map(|plan| match &plan.kind {
                Is::Object(members) => Some(members),
                _ => None,
            })
            .flatten()
            .filter(|(name, _)| {
                matches!(
                    name.as_str(),
                    "input" | "left" | "right" | "inputs" | "plan"
                )
            })
            .flat_map(|(_, below)| match &below.kind {
                Is::List(all) => all.iter().collect::<Vec<_>>(),
                _ => vec![below],
            })
            .collect();
    }
    deep
}

/// The whole query as one box: what is said of one that cannot be lowered.
///
/// # Errors
///
/// When the text is too long to say places in.
pub fn whole(profile: &'static Profile, query: &str, because: String) -> Result<Lowered, Refused> {
    let at = ByteSpan::new(0, query.len());
    let of = Boxed::new(
        &profile.language,
        Why::Unsupported,
        vec![Argument::Of(crate::form::Term::text(query))],
    );
    let main = Plan::boxed(of, Vec::new(), BoxRows::Any).at(at, &[]);
    let draft = object(vec![
        ("mir", text("1.0")),
        ("language", text(&profile.language)),
        ("profile", text(&profile.name)),
        ("plans", object(vec![("main", main.json())])),
        (
            "alert",
            Json {
                at: 0,
                kind: Is::Null,
            },
        ),
    ]);
    seal(draft, &Outline::default(), &Guide::default(), query.len()).map_or(
        Err(Refused::Long),
        |module| {
            Ok(Lowered {
                module,
                left_out: Vec::new(),
                gave_up: Some(because),
                mended: Vec::new(),
            })
        },
    )
}

fn said(broken: &Broken, query: &str) -> String {
    let there = |at: &(usize, usize)| query.get(at.0..at.1).unwrap_or_default().to_owned();
    match broken {
        Broken::Form(problems) => problems
            .iter()
            .map(|Problem { says, name, .. }| {
                name.as_ref()
                    .map_or_else(|| (*says).to_owned(), |name| format!("{says}: {name}"))
            })
            .collect::<Vec<_>>()
            .join("; "),
        Broken::Span => "a part of the draft says it is outside the text".to_owned(),
        Broken::Shape(at) => format!("the draft does not keep `{}`", there(at)),
        Broken::Stage(at) => format!("the draft has no `{}`", there(at)),
    }
}
