//! Falco's rule condition, the language of Falco and Sysdig Secure rules, as a
//! module of the detection MIR.
//!
//! The tree is libsinsp's own AST ([`opentide_falco::condition`]), so what is
//! lowered is what Falco would compile. A condition asks something of one event:
//! the module is a filter over the event source. [`Definitions`] holds what the
//! rule gives beside its condition.
//!
//! Verus: out of scope (rule 4): driven from `rowan` trees; `crate::seal` checks
//! what comes out

mod asked;
mod compare;
mod constant;
mod field;
mod host;
mod list;
#[cfg(verus_keep_ghost)]
pub mod meaning;
mod number;
mod operator;
mod pattern;
mod stand;

use std::collections::BTreeMap;
use std::sync::LazyLock;

use opentide_core::ByteSpan;
use opentide_falco::catalog::Catalog;
pub use opentide_falco::exceptions::{Exception, Item, Strs};
use opentide_falco::expr::{Expr, Span};

use crate::form::{Argument, Boxed, From, Plan, Predicate, Term, Why};
use crate::profile::{Profile, Wrong};
use crate::seal::Connective;
use crate::session::{Lowered, Refused, Session};
use crate::words::{Depends, OnFailure};
use vstd::prelude::*;

use stand::Place;

/// How many levels of predicates a condition and the macros in it may make before
/// the rest is a box. A module may nest 64 deep, terms within these included, and
/// checking one recurses for each level.
#[verus_verify]
const MAX_NEST: usize = 20;

/// How many macros one condition may expand. Macros that call each other twice
/// double with each level.
const MAX_EXPANSIONS: usize = 2_000;

/// What a rule gives beside its condition.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone)]
pub struct Definitions {
    /// The event source: `syscall`, or a plugin's.
    pub source: String,
    /// The macros by name: the text of each one's condition.
    pub macros: BTreeMap<String, String>,
    /// The lists by name: their items, which may name other lists.
    pub lists: BTreeMap<String, Vec<String>>,
    /// The rule's exceptions.
    pub exceptions: Vec<Exception>,
    /// The condition a fragment is appended to: a text that starts with `and`
    /// or `or`.
    pub appends_to: Option<String>,
    /// Whether a name that is not above may be one of Falco's default rules'
    /// macros or lists, which Falco loads before a user's rules.
    pub default_rules: bool,
    /// Whether no macro or list is missing above. A bare name after `in` that no
    /// list has is then the text it is, as Falco reads it; else it may be a list
    /// that nobody gave, and is a box.
    pub complete: bool,
}

impl Default for Definitions {
    fn default() -> Self {
        Self {
            source: "syscall".to_owned(),
            macros: BTreeMap::new(),
            lists: BTreeMap::new(),
            exceptions: Vec::new(),
            appends_to: None,
            default_rules: true,
            complete: false,
        }
    }
}

/// The profile of the language.
///
/// # Errors
///
/// What is wrong with its text.
pub fn profile() -> Result<&'static Profile, &'static Wrong> {
    static PROFILE: LazyLock<Result<Profile, Wrong>> = LazyLock::new(|| {
        Profile::read(&[opentide_dataset::text!(
            "data/catalogs/falco/mir/profile.toml"
        )])
    });
    PROFILE.as_ref()
}

/// Lowers a condition.
///
/// # Errors
///
/// When the text is empty, when libsinsp would not read it, or when it is too
/// long to say places in.
pub fn lower(query: &str, definitions: &Definitions) -> Result<Lowered, Refused> {
    let profile = profile().map_err(|wrong| Refused::Syntax(None, wrong.0.clone()))?;
    if query.trim().is_empty() {
        return Err(Refused::Empty);
    }
    let (ast, shift) = opentide_falco::condition(query).map_err(|error| {
        let at = query.floor_char_boundary(error.offset);
        Refused::Syntax(Some(ByteSpan::new(at, at)), error.message)
    })?;
    let mut work = Work::new(Session::new(profile, query), definitions);
    let text = Text { text: query, shift };
    let all = ByteSpan::new(0, query.len());
    let condition = if shift > 0 && !work.stands_alone(query) {
        // Falco joins the texts, so an `or` of the first would take in what the
        // fragment joins with `and`.
        let why = if definitions.appends_to.is_some() {
            Why::Unsupported
        } else {
            Why::Unresolved
        };
        work.boxed(
            opentide_falco::TUNED_RULE,
            why,
            vec![Argument::Row],
            None,
            all,
        )
    } else {
        let whole = Written::of(&ast, text, 0);
        work.outline(&whole, text);
        work.predicate(&whole, text, 0)
    };
    let source = std::slice::from_ref(&definitions.source);
    let mut plan = Plan::source(source)
        .at(all, &[])
        .filter(condition)
        .at(all, &[]);
    let exceptions = work.exceptions(all);
    if !exceptions.is_empty() {
        let mut exceptions = exceptions;
        let not = if exceptions.len() == 1 {
            exceptions.remove(0)
        } else {
            Predicate::all(exceptions).at(all, &[])
        };
        plan = plan.filter(not).with("from", From::Rule).at(all, &[]);
    }
    work.session.finish_boxing(plan)
}

/// Whether each of some exceptions holds for an event of a rule. They are not of its
/// text, so what this makes has a place in none.
///
/// # Errors
///
/// The profile's.
pub(crate) fn excepted(
    exceptions: &[&Exception],
    definitions: &Definitions,
) -> Result<Vec<Option<Predicate>>, String> {
    let profile = profile().map_err(|wrong| wrong.0.clone())?;
    let mut work = Work::new(Session::new(profile, ""), definitions);
    let nowhere = ByteSpan::new(0, 0);
    let mut one = |exception: &&Exception| work.exception(exception, nowhere);
    Ok(exceptions.iter().map(&mut one).collect())
}

/// A text that spans are into, and how far on the spans are.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, Copy)]
struct Text<'t> {
    text: &'t str,
    shift: usize,
}

impl<'t> Text<'t> {
    /// Where a part of the tree is in the text, without the blanks around it.
    fn span(self, of: Span) -> ByteSpan {
        let len = self.text.len();
        let end = self
            .text
            .floor_char_boundary(of.end.saturating_sub(self.shift).min(len));
        let start = self
            .text
            .floor_char_boundary(of.start.saturating_sub(self.shift).min(end));
        let part = self.part(ByteSpan::new(start, end));
        let blank = |c: char| c.is_ascii_whitespace() || c == '\u{8}';
        let start = start + (part.len() - part.trim_start_matches(blank).len());
        let rest = self.part(ByteSpan::new(start, end));
        let end = start + rest.trim_end_matches(blank).len();
        ByteSpan::new(start, end)
    }

    /// The text of a place.
    fn part(self, at: ByteSpan) -> &'t str {
        self.text.get(at.start..at.end).unwrap_or_default()
    }
}

verus! {

/// The page the meaning speaks of.
spec fn page(of: Text<'_>) -> meaning::Page {
    meaning::Page { text: of.text@, shift: of.shift as nat }
}

} // verus!

#[verus_verify]
impl<'t> Text<'t> {
    /// The text of a part of the tree.
    // unproved(no-promise): which text a place has, without the blanks around it
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        ensures
            r@ == meaning::wording(page(self), of),
    )]
    fn of(self, of: Span) -> &'t str {
        self.part(self.span(of))
    }
}

struct Work<'q> {
    session: Session<'q>,
    definitions: &'q Definitions,
    catalog: &'static Catalog,
    expanding: Vec<String>,
    expansions: usize,
    /// Whether a part is past a limit of this lowering, and says nothing.
    cut: bool,
}

/// A part of a condition as the query writes it. The tree has one `not` for an
/// odd number of them in a row and none for an even one, and the module keeps
/// each, so they are read from the text before the part.
struct Written<'e> {
    /// The place of each `not` with what it negates, the outermost first.
    nots: Vec<ByteSpan>,
    /// What they negate: no `not`.
    of: &'e Expr,
    at: ByteSpan,
}

impl<'e> Written<'e> {
    /// A part before which nothing but connectives, blanks and parentheses
    /// stands since `from`.
    fn of(mut of: &'e Expr, text: Text<'_>, from: usize) -> Self {
        let mut said = Vec::new();
        while let Expr::Not(part, at) = of {
            said.push(text.span(*at));
            of = part;
        }
        let at = text.span(of.span());
        let before = text.part(ByteSpan::new(from.min(at.start), at.start));
        let mut nots: Vec<ByteSpan> = Vec::new();
        // From the part outwards: how many parentheses open since, and the end
        // of what they hold.
        let mut end = at.end;
        let mut rest = before;
        while let Some(last) = rest.chars().next_back() {
            if last == '(' {
                let after = text.part(ByteSpan::new(end, text.text.len()));
                end += after.find(')').map_or(0, |close| close + 1);
            } else if last.is_ascii_alphabetic() {
                // libsinsp needs no blank between `and` and `not`.
                if rest.ends_with("not") {
                    let start = from.min(at.start) + rest.len() - "not".len();
                    nots.push(ByteSpan::new(start, end));
                }
                rest = rest.trim_end_matches(|c: char| c.is_ascii_alphabetic());
                continue;
            }
            rest = rest.get(..rest.len() - last.len_utf8()).unwrap_or_default();
        }
        nots.reverse();
        // The tree decides what the condition means.
        if nots.len() % 2 != said.len() % 2 {
            nots = said;
        }
        Self { nots, of, at }
    }

    /// The place of all of it.
    fn whole(&self) -> ByteSpan {
        self.nots.first().copied().unwrap_or(self.at)
    }
}

/// The parts of a chain of one connective, whatever its parentheses, in their
/// order.
fn chain<'e>(of: &'e Expr, text: Text<'_>) -> Vec<Written<'e>> {
    let all = matches!(of, Expr::And(..));
    let start = text.span(of.span()).start;
    let mut parts = Vec::new();
    let mut rest = vec![(of, start)];
    while let Some((next, from)) = rest.pop() {
        let part = Written::of(next, text, from);
        match part.of {
            Expr::And(children, _) | Expr::Or(children, _)
                if part.nots.is_empty() && matches!(part.of, Expr::And(..)) == all =>
            {
                let mut from = part.at.start;
                let below = rest.len();
                for child in children {
                    rest.push((child, from));
                    from = text.span(child.span()).end;
                }
                if let Some(added) = rest.get_mut(below..) {
                    added.reverse();
                }
            }
            _ => parts.push(part),
        }
    }
    parts
}

impl<'q> Work<'q> {
    fn new(session: Session<'q>, definitions: &'q Definitions) -> Self {
        Self {
            session,
            definitions,
            catalog: Catalog::cached(),
            expanding: Vec::new(),
            expansions: 0,
            cut: false,
        }
    }

    /// Says to the session which connectives the query writes.
    fn outline(&mut self, part: &Written<'_>, text: Text<'_>) {
        for (n, not) in part.nots.iter().enumerate() {
            let below = part.nots.get(n + 1).copied().unwrap_or(part.at);
            self.session.connective(*not, Connective::Not, &[below]);
        }
        let what = match part.of {
            Expr::And(..) => Connective::All,
            Expr::Or(..) => Connective::Any,
            _ => return,
        };
        let parts = chain(part.of, text);
        let at: Vec<ByteSpan> = parts.iter().map(Written::whole).collect();
        self.session.connective(part.at, what, &at);
        for part in &parts {
            self.outline(part, text);
        }
    }

    /// A part of a condition as a predicate, with its place.
    fn predicate(&mut self, part: &Written<'_>, text: Text<'_>, depth: usize) -> Predicate {
        // A `not` is two levels of the module: it and its `settle`.
        let fit = MAX_NEST.saturating_sub(depth).div_ceil(2);
        let mut made = if let Some(deep) = part.nots.get(fit) {
            self.too_deep(*deep, text)
        } else {
            self.positive(part, text, depth + 2 * part.nots.len())
        };
        let within = part.nots.iter().skip(1).copied().chain([part.at]);
        let levels: Vec<_> = part.nots.iter().copied().zip(within).take(fit).collect();
        for (not, below) in levels.into_iter().rev() {
            let settled = Predicate::settle(made).at(self.session.place(below), self.session.via());
            made = Predicate::not(settled).at(self.session.place(not), self.session.via());
        }
        made
    }

    fn too_deep(&mut self, at: ByteSpan, text: Text<'_>) -> Predicate {
        let part = Argument::Of(Term::text(text.part(at)));
        self.boxed("condition", Why::Unsupported, vec![part], None, at)
    }

    /// Where a part is, with the macros around it.
    fn here(&self, at: ByteSpan) -> Place<'_> {
        Place {
            at: self.session.place(at),
            via: self.session.via(),
        }
    }

    /// The same without its `not`s.
    fn positive(&mut self, part: &Written<'_>, text: Text<'_>, depth: usize) -> Predicate {
        let at = part.at;
        if depth >= MAX_NEST {
            return self.too_deep(at, text);
        }
        match part.of {
            Expr::And(..) | Expr::Or(..) => {
                let parts = chain(part.of, text)
                    .iter()
                    .map(|part| self.predicate(part, text, depth + 1))
                    .collect();
                let made = if matches!(part.of, Expr::And(..)) {
                    Predicate::all(parts)
                } else {
                    Predicate::some_of(parts)
                };
                made.at(self.session.place(at), self.session.via())
            }
            Expr::Identifier(name, _) => self.name(name, at, depth),
            Expr::Unary { left, span, .. } => {
                let made = compare::unary(self.definitions, left, text, *span, self.here(at));
                self.cut |= made.cut;
                made.of
            }
            Expr::Binary {
                left,
                op,
                right,
                span,
                ..
            } => {
                let mut used = Vec::new();
                let sides = (&**left, op.as_str(), &**right);
                let place = self.here(at);
                let made = compare::binary(self.definitions, sides, text, *span, place, &mut used);
                for name in used {
                    self.session.used(format!("list::{name}"));
                }
                self.cut |= made.cut;
                made.of
            }
            _ => self.too_deep(at, text),
        }
    }

    /// A box where a test stands.
    fn boxed(
        &mut self,
        name: &str,
        why: Why,
        args: Vec<Argument>,
        reads: Option<Depends>,
        at: ByteSpan,
    ) -> Predicate {
        let mut of = Boxed::new(name, why, args);
        of.reads = reads;
        self.boxed_as(of, at)
    }

    fn boxed_as(&mut self, mut of: Boxed, at: ByteSpan) -> Predicate {
        // A condition is true or false: where the host has no answer it is false.
        of.on_failure = Some(OnFailure::Missing);
        let place = self.session.place(at);
        let term = Term::boxed(of).at(place, self.session.via());
        Predicate::truth(term).at(place, self.session.via())
    }

    /// Whether the condition a fragment is appended to can be read as one
    /// part of it: `or` binds last, so an appended `or` always can, and an
    /// appended `and` only where the condition has no `or` of its own.
    fn stands_alone(&self, fragment: &str) -> bool {
        if fragment.trim_start().starts_with("or") {
            return true;
        }
        self.definitions
            .appends_to
            .as_deref()
            .is_some_and(|condition| {
                matches!(
                    opentide_falco::condition(condition),
                    Ok((ref ast, 0)) if !matches!(ast, Expr::Or(..))
                )
            })
    }

    /// The condition of a macro, and where it is from.
    fn macro_of(&self, name: &str) -> Option<(&'q str, &'q str)> {
        let definitions: &'q Definitions = self.definitions;
        if name == opentide_falco::TUNED_RULE {
            return definitions.appends_to.as_deref().map(|c| (c, "rule"));
        }
        if let Some(condition) = definitions.macros.get(name) {
            return Some((condition, "rule"));
        }
        let catalog: &'static Catalog = self.catalog;
        catalog
            .macros
            .get(name)
            .filter(|m| definitions.default_rules && m.source == definitions.source)
            .map(|m| (m.condition.as_str(), m.origin.as_str()))
    }

    /// A macro, expanded in place.
    fn name(&mut self, name: &str, at: ByteSpan, depth: usize) -> Predicate {
        let row = || vec![Argument::Row];
        let Some((condition, from)) = self.macro_of(name) else {
            return self.boxed(name, Why::Unresolved, row(), None, at);
        };
        // Falco refuses a macro that calls itself.
        if self.expanding.iter().any(|n| n == name) {
            return self.boxed(name, Why::Closed, row(), None, at);
        }
        if self.expansions >= MAX_EXPANSIONS {
            return self.boxed(name, Why::Unsupported, row(), None, at);
        }
        let Ok((ast, 0)) = opentide_falco::condition(condition) else {
            return self.boxed(name, Why::Closed, row(), None, at);
        };
        self.expansions += 1;
        self.session.used(format!("macro::{name}"));
        self.session.enter(name, at, from);
        self.expanding.push(name.to_owned());
        let text = Text {
            text: condition,
            shift: 0,
        };
        let made = self.predicate(&Written::of(&ast, text, 0), text, depth + 1);
        self.expanding.pop();
        self.session.leave();
        made
    }

    /// The `not (...)` of each exception, as Falco writes them into the
    /// condition.
    fn exceptions(&mut self, all: ByteSpan) -> Vec<Predicate> {
        let definitions: &'q Definitions = self.definitions;
        let mut made = Vec::new();
        for exception in &definitions.exceptions {
            self.session.enter(&exception.name, all, "rule");
            let at = self.session.place(all);
            if let Some(inner) = self.exception(exception, all) {
                let inner = inner.at(at, self.session.via());
                made.push(Predicate::not(inner).at(at, self.session.via()));
            }
            self.session.leave();
        }
        made
    }

    /// Whether an exception holds for an event; `None` for one that says nothing.
    fn exception(&mut self, exception: &Exception, all: ByteSpan) -> Option<Predicate> {
        let inner = match written(exception).transpose()? {
            Ok(written) => match opentide_falco::condition(&written) {
                Ok((ast, 0)) => {
                    let text = Text {
                        text: &written,
                        shift: 0,
                    };
                    self.predicate(&Written::of(&ast, text, 0), text, 3)
                }
                // Falco refuses the rule.
                _ => {
                    let part = vec![Argument::Of(Term::text(&written))];
                    self.boxed("exceptions", Why::Closed, part, None, all)
                }
            },
            Err(why) => self.boxed("exceptions", why, vec![Argument::Row], None, all),
        };
        Some(Predicate::settle(inner))
    }
}

/// An item as Falco writes it: in quotes when it has a blank.
fn quoted(item: &str) -> String {
    if item.contains(' ') && !item.starts_with(['"', '\'']) {
        format!("\"{item}\"")
    } else {
        item.to_owned()
    }
}

fn scalar(item: &Item) -> Option<&str> {
    match item {
        Item::Scalar(of) => Some(of),
        Item::List(_) => None,
    }
}

/// The text Falco's `build_rule_exception_infos` makes of an exception, or that
/// it adds nothing to the condition.
///
/// # Errors
///
/// `Closed` where Falco refuses the rule for it, and `Unresolved` where it adds
/// values to an exception that nobody gave.
fn written(exception: &Exception) -> Result<Option<String>, Why> {
    let Some(fields) = exception.fields.as_ref() else {
        let nothing = exception.values.is_empty();
        return if nothing {
            Ok(None)
        } else {
            Err(Why::Unresolved)
        };
    };
    let trimmed = |comp: &String| comp.trim_matches([' ', '\t', '\r', '\n']).to_owned();
    let comps: Vec<String> = match (&exception.comps, fields) {
        (Some(Strs::One(of)), _) => vec![trimmed(of)],
        (Some(Strs::Many(_)), Strs::One(_)) => return Err(Why::Closed),
        (Some(Strs::Many(of)), Strs::Many(_)) => of.iter().map(trimmed).collect(),
        (None, Strs::One(_)) => vec!["in".to_owned()],
        (None, Strs::Many(of)) => vec!["=".to_owned(); of.len()],
    };
    let takes_list =
        |comp: &str| comp.contains(' ') || matches!(comp, "in" | "pmatch" | "intersects");
    let texts = |of: &[Item]| -> Result<Vec<String>, Why> {
        of.iter()
            .map(|item| scalar(item).map(quoted).ok_or(Why::Closed))
            .collect()
    };
    match fields {
        Strs::One(field) => {
            let comp = comps.first().ok_or(Why::Closed)?;
            if !takes_list(comp) {
                return Err(Why::Closed);
            }
            let values = texts(&exception.values)?;
            Ok((!values.is_empty()).then(|| format!("({field} {comp} ({}))", values.join(", "))))
        }
        Strs::Many(fields) => {
            if comps.len() != fields.len() {
                return Err(Why::Closed);
            }
            let mut rows = Vec::new();
            for row in &exception.values {
                let Item::List(items) = row else {
                    return Err(Why::Closed);
                };
                if items.len() != fields.len() {
                    return Err(Why::Closed);
                }
                let mut checks = Vec::new();
                for ((field, comp), item) in fields.iter().zip(&comps).zip(items) {
                    let value = match item {
                        Item::List(of) => format!("({})", texts(of)?.join(", ")),
                        Item::Scalar(of) if takes_list(comp) && !of.starts_with('(') => {
                            format!("({of})")
                        }
                        Item::Scalar(of) if takes_list(comp) => of.clone(),
                        Item::Scalar(of) => quoted(of),
                    };
                    checks.push(format!("{field} {comp} {value}"));
                }
                rows.push(format!("({})", checks.join(" and ")));
            }
            Ok((!rows.is_empty()).then(|| format!("({})", rows.join(" or "))))
        }
    }
}
