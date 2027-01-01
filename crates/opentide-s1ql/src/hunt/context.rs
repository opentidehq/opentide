//! What reading an expression of a hunt knows of its names, and the forms that only a
//! hunt has. A rule body is read with a context that knows nothing.
//!
//! Verus: out of scope (rule 4): it reads `rowan` trees

use std::collections::{HashMap, HashSet};

use opentide_core::ByteSpan;
use opentide_parse::ast::AstNode;

use super::calls::gives_list;
use super::{Agg, Whole, Window, Within};
use crate::ast;
use crate::catalog::Catalog;
use crate::reading::{
    Against, Form, Function, Held, Literal, Math, Over, Part, Says, Sign, What, part, spanned,
    strip,
};

/// What a column or an expression holds. A list is what no module says of a column, and
/// decides which function a name is.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum Kind {
    /// A number, or the text `NaN` or `Infinity` that arithmetic may give.
    Number,
    /// A number, and never one of those texts.
    Sure,
    Text,
    Bool,
    Time,
    List,
    /// A list on some rows, and something else on others.
    Mixed,
}

impl Kind {
    // unproved(pending #5731): what a hunt's commands say of its names is not proved
    pub(super) const fn what(self) -> Option<What> {
        match self {
            Self::Number | Self::Sure => Some(What::Number),
            Self::Text => Some(What::Text),
            Self::Bool => Some(What::Bool),
            Self::Time => Some(What::Time),
            Self::List | Self::Mixed => None,
        }
    }

    /// What is known of a value that is one of two.
    // unproved(pending #5731): what a hunt's commands say of its names is not proved
    pub(super) fn agrees(self, other: Self) -> Option<Self> {
        match (self, other) {
            (Self::Number, Self::Sure) | (Self::Sure, Self::Number) => Some(Self::Number),
            _ => (self == other).then_some(self),
        }
    }
}

/// Which of the values that an expression may have are lists.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum Lists {
    /// None is.
    None,
    /// Some are.
    Some,
    /// Each is one, or null.
    All,
    /// It is null.
    Null,
}

impl Lists {
    /// The same of one of two values.
    // unproved(pending #5731): what a hunt's commands say of its names is not proved
    const fn or(self, other: Self) -> Self {
        match (self, other) {
            (Self::Null, one) | (one, Self::Null) => one,
            (Self::All, Self::All) => Self::All,
            (Self::None, Self::None) => Self::None,
            _ => Self::Some,
        }
    }
}

// unproved(pending #5731): what a hunt's commands say of its names is not proved
const fn of_what(what: What) -> Kind {
    match what {
        What::Number => Kind::Number,
        What::Text => Kind::Text,
        What::Bool => Kind::Bool,
        What::Time => Kind::Time,
    }
}

/// What the commands a pipeline has passed say of its names.
#[derive(Debug, Default)]
pub(super) struct Scope {
    /// A command made the columns: no name is a field of the event any more.
    pub fresh: bool,
    /// The names a command defined, in the order they were first defined.
    pub defined: Vec<String>,
    /// Those of them that a `let` only copied from a field of the event.
    pub copied: HashSet<String>,
    /// The names that a `let` defined, and no other command.
    pub by_let: HashSet<String>,
    /// The names that were read as a field of the event, which the events then have.
    pub stored: HashSet<String>,
    /// `== null` is accepted in a filter.
    pub nulls: bool,
    /// A `group`, `sort` or `limit` has passed.
    pub capped: bool,
    /// What a column that a command made is known to hold.
    pub kinds: HashMap<String, Kind>,
}

impl Scope {
    /// Whether a name is the event's own field.
    // unproved(pending #5731): what a hunt's commands say of its names is not proved
    pub fn raw(&self, name: &str) -> bool {
        !self.fresh && !self.defined.iter().any(|defined| defined == name)
    }

    /// The columns a command made are all there are.
    // unproved(pending #5731): what a hunt's commands say of its names is not proved
    pub fn new_table(&mut self, kinds: Vec<(String, Option<Kind>)>) {
        self.fresh = true;
        self.defined.clear();
        self.copied.clear();
        self.by_let.clear();
        self.kinds = kinds
            .into_iter()
            .filter_map(|(name, kind)| Some((name, kind?)))
            .collect();
    }

    /// A column beside the others, which is no copy.
    // unproved(pending #5731): what a hunt's commands say of its names is not proved
    pub fn defines(&mut self, name: &str, kind: Option<Kind>) {
        match kind {
            Some(kind) => {
                self.kinds.insert(name.to_owned(), kind);
            }
            None => {
                self.kinds.remove(name);
            }
        }
        self.copied.remove(name);
        self.by_let.remove(name);
        if !self.defined.iter().any(|defined| defined == name) {
            self.defined.push(name.to_owned());
        }
    }
}

/// The aggregates of the `group` whose assignments are being read.
#[derive(Debug, Default)]
pub(super) struct Collected {
    pub aggs: Vec<Agg>,
    /// Where the value of the assignment being read is, and its name: the column of an
    /// aggregate that is all of it.
    pub direct: Option<(ByteSpan, String)>,
    /// The columns of the aggregates, and whether each gives a list.
    pub(super) lists: HashMap<String, bool>,
    /// The columns of the aggregates that give a number, and never `NaN`.
    pub(super) sure: HashSet<String>,
    made: usize,
}

impl Collected {
    /// The aggregates of a command whose aggregate at a place has this name.
    pub(super) fn of(at: ByteSpan, name: String) -> Self {
        Self {
            direct: Some((at, name)),
            ..Self::default()
        }
    }

    // unproved(pending #5731): what a hunt's commands say of its names is not proved
    pub(super) fn column(&mut self, at: ByteSpan) -> String {
        match &self.direct {
            Some((whole, name)) if *whole == at => name.clone(),
            _ => {
                self.made += 1;
                format!("$agg{}", self.made)
            }
        }
    }
}

/// What the expression being read may name.
#[derive(Debug, Default)]
#[expect(
    clippy::struct_excessive_bools,
    reason = "each is one fact of its own about where the expression stands"
)]
pub(crate) struct Cx {
    /// Whether the expression is of a hunt: a rule body has none of what follows.
    pub(crate) hunt: bool,
    /// The expression is an initial filter, which alone has the fields of a shortcut.
    pub(super) initial: bool,
    /// The expression is a condition of a filter, where `== null` waits for a table.
    pub(crate) filter: bool,
    pub(super) scope: Scope,
    /// The parameter of the function being read.
    pub(super) params: Vec<String>,
    /// What the same `let` has assigned so far.
    pub(super) assigned: HashMap<String, Part>,
    /// Inside an aggregate's argument, where a quoted number stays a text.
    pub(super) strict: bool,
    pub(super) group: Option<Collected>,
    /// The aggregates over the whole table of the command being read; `None` where the
    /// command takes none.
    pub(super) windows: Option<Vec<Window>>,
    /// The subqueries of the command being read.
    pub(super) within: Vec<Within>,
    /// How many pipelines this one is inside of.
    pub(super) nesting: u32,
}

/// The most parts of an assigned value that another assignment of its `let` reads.
const MOST_ASSIGNED: u32 = 32;

impl Cx {
    pub(crate) fn rule() -> Self {
        Self::default()
    }

    pub(super) fn hunt() -> Self {
        Self {
            hunt: true,
            ..Self::default()
        }
    }

    /// Whether a filter here accepts `== null`.
    pub(crate) const fn scope_nulls(&self) -> bool {
        self.scope.nulls
    }

    /// A context for a pipeline inside this one, which has none of its names.
    pub(super) fn inner(&self) -> Self {
        Self {
            nesting: self.nesting,
            ..Self::hunt()
        }
    }

    /// What a name stands for where it is written.
    // unproved(pending #5731): what a hunt's commands say of its names is not proved
    pub(crate) fn name(&mut self, name: String, at: ByteSpan, levels: u32) -> Says {
        if !self.hunt {
            return Says::Field(name);
        }
        // `\$sort0`: a module has columns of its own with such names.
        if name.starts_with('$') {
            return Says::Refused;
        }
        if self.params.contains(&name) {
            return Says::Element(name);
        }
        let read = self.column(name.clone());
        let Some(assigned) = self.assigned.get(&name) else {
            if self.scope.raw(&name) {
                self.scope.stored.insert(name);
            }
            return read;
        };
        // No page says whether a `let` reads what it has just assigned.
        let parts = parts_of(assigned);
        if parts > MOST_ASSIGNED || levels < parts.min(levels_of(assigned)).saturating_add(2) {
            return Says::Other(Form::Deep);
        }
        let read = Part { at, says: read };
        Says::Either(
            "same-command-name".to_owned(),
            Box::new(read),
            Box::new(assigned.clone()),
        )
    }

    /// A name as the command finds it: a field of the event, or a column.
    // unproved(pending #5731): what a hunt's commands say of its names is not proved
    pub(super) fn column(&self, name: String) -> Says {
        if self.scope.raw(&name) {
            if !self.strict {
                return Says::Field(name);
            }
            let held = Held {
                what: catalogued(&name).map(of_what_kind),
                own: false,
            };
            let column = if name == "timestamp" {
                "$time".to_owned()
            } else {
                name
            };
            return Says::Column(column, held);
        }
        let held = Held {
            what: self.scope.kinds.get(&name).and_then(|kind| kind.what()),
            own: !self.strict && self.scope.copied.contains(&name),
        };
        Says::Column(name, held)
    }

    /// Whether a name holds times after the commands that are read.
    // unproved(pending #5731): what a hunt's commands say of its names is not proved
    fn holds_time(&self, name: &str) -> bool {
        if self.scope.raw(name) {
            return catalogued(name) == Some(Kind::Time);
        }
        self.scope.kinds.get(name) == Some(&Kind::Time)
    }

    /// Whether a value is a field of the event as it is, or a copy of one.
    // unproved(library): it reads a `rowan` tree or the catalogue
    pub(super) fn copies(&self, of: &ast::Expr) -> bool {
        let ast::Expr::Field(field) = of else {
            return false;
        };
        crate::reading::field_name(field).is_some_and(|name| {
            !name.starts_with('$')
                && !self.assigned.contains_key(&name)
                && (self.scope.raw(&name) || self.scope.copied.contains(&name))
        })
    }

    /// What an expression is known to hold.
    // unproved(pending #5731): what a hunt's commands say of its names is not proved
    pub(super) fn kind(&self, of: &Part) -> Option<Kind> {
        match self.lists(of) {
            Lists::All => Some(Kind::List),
            Lists::Some => Some(Kind::Mixed),
            Lists::None | Lists::Null => match kind_of(of)? {
                What::Number if self.is_sure(of) => Some(Kind::Sure),
                what => Some(of_what(what)),
            },
        }
    }

    /// Whether what gives a number never gives `NaN` or `Infinity`: what the lowering's
    /// `maybe_nan` asks, and of a column what the commands before say.
    // unproved(pending #5731): what a hunt's commands say of its names is not proved
    fn is_sure(&self, of: &Part) -> bool {
        match &of.says {
            // A literal below 0.
            Says::Minus(of) => matches!(of.says, Says::Literal(Literal::Number(_))),
            Says::Math(..) => false,
            Says::Call(f, _, args) => match f {
                Function::Number | Function::ListSum | Function::ListMean => false,
                Function::ListMin | Function::ListMax => false,
                Function::Min | Function::Max => args.iter().all(|of| self.is_sure(of)),
                _ => true,
            },
            Says::Choose(_, a, b) | Says::Either(_, a, b) => self.is_sure(a) && self.is_sure(b),
            Says::Column(name, held) => self.sure_column(name, *held),
            _ => true,
        }
    }

    // unproved(pending #5731): what a hunt's commands say of its names is not proved
    fn sure_column(&self, name: &str, held: Held) -> bool {
        if let Some(window) = self.windows.iter().flatten().find(|w| w.column == name) {
            return window.gives == Whole::Count
                || window.of.as_ref().is_some_and(|of| self.numbers(of));
        }
        if let Some(group) = &self.group
            && group.lists.contains_key(name)
        {
            return group.sure.contains(name);
        }
        if self.scope.raw(name) {
            return held.what == Some(What::Number);
        }
        self.scope.kinds.get(name) == Some(&Kind::Sure)
    }

    /// Whether the values of an expression are surely numbers or null.
    // unproved(pending #5731): what a hunt's commands say of its names is not proved
    pub(super) fn numbers(&self, of: &Part) -> bool {
        matches!(self.kind(of), Some(Kind::Sure | Kind::Time))
    }

    /// Whether a value is a list. Of several values that it may be, a null says nothing.
    // unproved(pending #5731): what a hunt's commands say of its names is not proved
    pub(super) fn lists(&self, of: &Part) -> Lists {
        let told = |list: bool| if list { Lists::All } else { Lists::None };
        match &of.says {
            Says::Column(name, _) => {
                match self.group.as_ref().and_then(|group| group.lists.get(name)) {
                    Some(list) => told(*list),
                    None => match self.scope.kinds.get(name) {
                        Some(Kind::List) => Lists::All,
                        Some(Kind::Mixed) => Lists::Some,
                        _ => Lists::None,
                    },
                }
            }
            Says::Call(_, name, _) => told(gives_list(name)),
            Says::Over(Over::Map | Over::Filter, ..) => Lists::All,
            Says::Choose(_, a, b) | Says::Either(_, a, b) => self.lists(a).or(self.lists(b)),
            Says::Any(parts) => parts
                .iter()
                .fold(Lists::Null, |all, part| all.or(self.lists(part))),
            Says::Literal(Literal::Null) => Lists::Null,
            _ => Lists::None,
        }
    }

    /// `x == null` where SentinelOne accepts it: `x` is not there.
    // unproved(pending #5731): what a hunt's commands say of its names is not proved
    pub(crate) fn absent(at: ByteSpan, left: Part, null: Part) -> Says {
        let missing = |of: Part| {
            let present = Says::Compare(
                Box::new(of),
                Sign::Ne,
                Against::Part(Box::new(null.clone())),
            );
            Says::Not(Box::new(Part { at, says: present }))
        };
        match left.says {
            // Of several fields, each is asked by itself.
            Says::Each(all, fields) => {
                let tests = fields
                    .into_iter()
                    .map(|field| {
                        if field.says == Says::Shortcut {
                            field
                        } else {
                            let says = missing(field);
                            Part { at, says }
                        }
                    })
                    .collect();
                if all {
                    Says::All(tests)
                } else {
                    Says::Any(tests)
                }
            }
            says => missing(Part { at: left.at, says }),
        }
    }

    /// `#hash` compared with something in an initial filter: the fields SentinelOne
    /// documents of that kind, and whatever else it searches. `None` where it stays a
    /// shortcut.
    // unproved(library): it reads a `rowan` tree or the catalogue
    pub(crate) fn shortcut(
        &mut self,
        of: &ast::ShortcutField,
        values: Option<usize>,
        levels: u32,
    ) -> Option<Part> {
        if !self.initial {
            return None;
        }
        let token = of.shortcut_token()?;
        let written = token.text().trim_start_matches('#').to_ascii_lowercase();
        let fields = shortcut_fields(&written);
        // What is not a value or a field is written for one field alone.
        let cheap = match values {
            Some(values) => fields.len().saturating_mul(values.max(1)) <= 10_000,
            None => fields.len() <= 1,
        };
        if fields.is_empty() || !cheap {
            return None;
        }
        let at = spanned(of.syntax());
        let mut parts: Vec<Part> = Vec::with_capacity(fields.len() + 1);
        for field in fields {
            let says = self.name(field.to_owned(), at, levels);
            parts.push(Part { at, says });
        }
        parts.push(Part {
            at,
            says: Says::Shortcut,
        });
        Some(Part {
            at,
            says: Says::Each(false, parts),
        })
    }

    /// The side of an `in` that is a field: a quoted number is converted for it inside
    /// an aggregate too.
    // unproved(library): it reads a `rowan` tree or the catalogue
    pub(crate) fn listed(&mut self, of: &ast::Expr, levels: u32) -> Part {
        let strict = self.strict;
        if matches!(strip(of.clone()), ast::Expr::Field(_)) {
            self.strict = false;
        }
        let made = part(of, levels, self);
        self.strict = strict;
        made
    }

    /// `field in (query | …)`: what the query finds, where the field is the event's and
    /// the query gives a column of its name.
    ///
    /// SentinelOne tests the field as it is stored, wherever the filter stands. "On a field
    /// created by `let` it matches nothing": it is one of no values. Of one that a `let`
    /// overwrote, the table no longer has the stored value, so the test is not said.
    /// A tenant's events may have fields that the catalogue lacks: a field counts as created
    /// where the catalogue lacks it and nothing before the end of this subquery reads it from
    /// the events.
    // unproved(library): it reads a `rowan` tree or the catalogue
    pub(crate) fn member(&mut self, left: &Part, query: &ast::Subquery, levels: u32) -> Against {
        let at = spanned(query.syntax());
        let other = Against::Part(Box::new(Part {
            at,
            says: Says::Other(Form::Subquery),
        }));
        if self.scope.capped {
            return other;
        }
        let (name, by_let) = match &left.says {
            Says::Field(name) => (name, false),
            Says::Column(name, _) if self.scope.by_let.contains(name) => (name, true),
            _ => return other,
        };
        let stages: Vec<ast::Stage> = query.stages().collect();
        let mut inner = self.inner();
        let made = super::read::pipeline(&mut inner, query.expr(), &stages, at, levels);
        let counted = inner.holds_time(name);
        self.scope.stored.extend(inner.scope.stored);
        if !made.columns.is_some_and(|columns| columns.contains(name)) {
            return other;
        }
        if by_let {
            return if self.scope.stored.contains(name) || Catalog::cached().field(name).is_some() {
                other
            } else {
                Against::List(Vec::new())
            };
        }
        let n = self.within.len();
        self.within.push(Within {
            hunt: made.hunt,
            column: name.clone(),
            counted,
        });
        Against::Part(Box::new(Part {
            at,
            says: Says::Found(n),
        }))
    }
}

/// What a published field holds.
// unproved(library): it reads a `rowan` tree or the catalogue
fn catalogued(name: &str) -> Option<Kind> {
    match Catalog::cached().field(name)?.ty.as_str() {
        "number" => Some(Kind::Sure),
        "string" => Some(Kind::Text),
        "boolean" => Some(Kind::Bool),
        "timestamp" if name == "timestamp" => Some(Kind::Time),
        _ => None,
    }
}

/// The kinds a field has are all ones a module says.
// unproved(pending #5731): what a hunt's commands say of its names is not proved
const fn of_what_kind(kind: Kind) -> What {
    match kind {
        Kind::Text => What::Text,
        Kind::Bool => What::Bool,
        Kind::Time => What::Time,
        Kind::Number | Kind::Sure | Kind::List | Kind::Mixed => What::Number,
    }
}

/// What an expression is known to give, as the lowering's `meaning::kind_of` defines it.
// unproved(pending #5731): what a hunt's commands say of its names is not proved
fn kind_of(of: &Part) -> Option<What> {
    let plain = |what: Option<What>| match what {
        Some(What::Time) => Some(What::Number),
        other => other,
    };
    let either = |a: &Part, b: &Part| {
        let (a, b) = (plain(kind_of(a)), plain(kind_of(b)));
        if a == b { a } else { None }
    };
    match &of.says {
        Says::All(_) | Says::Not(_) | Says::Compare(..) | Says::Pattern(_) => Some(What::Bool),
        Says::Any(parts) => parts
            .iter()
            .all(|part| kind_of(part) == Some(What::Bool))
            .then_some(What::Bool),
        Says::Minus(_) => Some(What::Number),
        Says::Math(a, Math::Plus, b) => {
            let (a, b) = (kind_of(a), kind_of(b));
            if a == Some(What::Text) || b == Some(What::Text) {
                Some(What::Text)
            } else {
                let number = Some(What::Number);
                (plain(a) == number && plain(b) == number).then_some(What::Number)
            }
        }
        Says::Math(..) => Some(What::Number),
        Says::Choose(_, a, b) | Says::Either(_, a, b) => either(a, b),
        Says::Call(f, _, args) => kind_of_call(*f, args),
        Says::Field(name) => catalogued(name).and_then(Kind::what),
        Says::Column(_, held) => held.what,
        Says::Over(Over::Any | Over::All, ..) => Some(What::Bool),
        Says::Literal(Literal::Text(_)) => Some(What::Text),
        Says::Literal(Literal::Number(_)) => Some(What::Number),
        Says::Literal(Literal::Bool(_)) => Some(What::Bool),
        _ => None,
    }
}

// unproved(pending #5731): what a hunt's commands say of its names is not proved
fn kind_of_call(f: Function, args: &[Part]) -> Option<What> {
    use Function as F;
    match f {
        F::Abs | F::Ceiling | F::Floor | F::Sqrt | F::Exp | F::Ln | F::Log | F::Pow => {
            Some(What::Number)
        }
        F::Len | F::Number | F::Start | F::End | F::Span | F::Percent | F::Size => {
            Some(What::Number)
        }
        F::ListSum | F::ListMean | F::ListMin | F::ListMax => Some(What::Number),
        F::Lower | F::Upper | F::Trim | F::TrimStart | F::TrimEnd => Some(What::Text),
        F::Substr | F::Replace | F::Join | F::ToJson | F::Text => Some(What::Text),
        F::Bool | F::IsEmpty | F::IsBlank | F::IsText => Some(What::Bool),
        F::IsIp | F::IsIpv4 | F::IsIpv6 => Some(What::Bool),
        F::InSubnet | F::IsRfc1918 | F::IsRfc4193 | F::Has => Some(What::Bool),
        F::Min | F::Max => match args {
            [a, b] => {
                let plain = |what: Option<What>| match what {
                    Some(What::Time) => Some(What::Number),
                    other => other,
                };
                let (a, b) = (plain(kind_of(a)), plain(kind_of(b)));
                if a == b { a } else { None }
            }
            _ => None,
        },
        F::Bucket => bucketed(args).then_some(What::Time),
        _ => None,
    }
}

/// Whether a `timebucket` has a width that is read, of a time where it names one.
// unproved(pending #5731): what a hunt's commands say of its names is not proved
fn bucketed(args: &[Part]) -> bool {
    let unit = match args {
        [unit] => unit,
        [time, unit] if kind_of(time) == Some(What::Time) => unit,
        _ => return false,
    };
    match &unit.says {
        Says::Literal(Literal::Text(unit)) => is_width(unit),
        _ => false,
    }
}

/// Whether a text names a length of `timebucket`: `1h`, `5 minutes`.
// unproved(pending #5731): what a hunt's commands say of its names is not proved
pub(super) fn is_width(unit: &str) -> bool {
    let unit = unit.trim();
    let word = unit.trim_start_matches(|c: char| c.is_ascii_digit());
    let digits = unit.len() - word.len();
    let number: Option<i64> = if digits == 0 {
        Some(1)
    } else {
        unit.get(..digits).and_then(|of| of.parse().ok())
    };
    let seconds: i64 = match word.trim() {
        "s" | "sec" | "secs" | "second" | "seconds" => 1,
        "m" | "min" | "mins" | "minute" | "minutes" => 60,
        "h" | "hr" | "hrs" | "hour" | "hours" => 3600,
        "d" | "day" | "days" => 86_400,
        _ => return false,
    };
    number
        .and_then(|n| n.checked_mul(seconds))
        .and_then(|n| n.checked_mul(1_000_000_000))
        .is_some_and(|length| length > 0)
}

/// The catalogued fields a shortcut searches, by how their names end.
fn endings(shortcut: &str) -> &'static [&'static str] {
    match shortcut {
        "cmdline" => &[".cmdline"],
        "filepath" => &[".file.path", ".image.path", "module.path"],
        "hash" => &[".md5", ".sha1", ".sha256"],
        "ip" => &[".ip.address"],
        "md5" => &[".md5"],
        "name" => &["process.name", "parent.name"],
        "sha1" => &[".sha1"],
        "sha256" => &[".sha256"],
        "storylineid" => &[".storyline.id"],
        "uid" => &[".uid"],
        "username" => &["process.user", "parent.user"],
        _ => &[],
    }
}

fn shortcut_fields(name: &str) -> Vec<&'static str> {
    Catalog::cached()
        .fields
        .iter()
        .map(|field| field.name.as_str())
        .filter(|field| {
            if name == "dns" {
                field.starts_with("event.dns.")
            } else {
                endings(name).iter().any(|end| field.ends_with(end))
            }
        })
        .collect()
}

/// How many levels of the module a small value is: what reading it costs, but that a choice
/// and its test are counted as they are written.
// unproved(pending #5731): what a hunt's commands say of its names is not proved
fn levels_of(of: &Part) -> u32 {
    let most = |parts: &[Part]| parts.iter().map(levels_of).max().unwrap_or(0);
    match &of.says {
        Says::Choose(when, a, b) => {
            let written = levels_of(when).max(levels_of(a)).saturating_add(3);
            written.max(levels_of(b).saturating_add(1))
        }
        Says::Either(_, a, b) => levels_of(a).max(levels_of(b)).saturating_add(2),
        Says::Compare(of, _, Against::Part(with)) => {
            levels_of(of).max(levels_of(with)).saturating_add(4)
        }
        Says::Not(of) => levels_of(of).saturating_add(1),
        Says::Call(f, _, args) => most(args).saturating_add(crate::reading::around(*f)),
        Says::Column(..) | Says::Field(_) | Says::Literal(_) => 1,
        // What else is written around its parts is counted by them.
        _ => parts_of(of).saturating_mul(4),
    }
}

/// How many parts a part is made of, itself one.
// unproved(pending #5731): what a hunt's commands say of its names is not proved
pub(super) fn parts_of(of: &Part) -> u32 {
    let mut count: u32 = 0;
    let mut open = vec![of];
    while let Some(next) = open.pop() {
        count = count.saturating_add(1);
        match &next.says {
            Says::All(of) | Says::Any(of) | Says::Each(_, of) | Says::Call(_, _, of) => {
                open.extend(of);
            }
            Says::Not(of) | Says::Minus(of) | Says::Path(of, _) => open.push(of),
            Says::Math(a, _, b) | Says::Either(_, a, b) | Says::Over(_, a, _, b) => {
                open.extend([&**a, &**b]);
            }
            Says::Choose(a, b, c) => open.extend([&**a, &**b, &**c]),
            Says::Compare(of, _, Against::Part(with)) => open.extend([&**of, &**with]),
            Says::Compare(of, _, Against::List(values)) => {
                count = count.saturating_add(u32::try_from(values.len()).unwrap_or(u32::MAX));
                open.push(of);
            }
            _ => {}
        }
    }
    count
}
