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

mod compare;
mod field;
mod pattern;

use std::collections::BTreeMap;
use std::sync::LazyLock;

use opentide_core::ByteSpan;
use opentide_falco::catalog::Catalog;
use opentide_falco::exceptions::{Exception, Item, Strs};
use opentide_falco::expr::{Expr, Span};

use crate::form::{Argument, Boxed, From, Plan, Predicate, Term, Why};
use crate::profile::{Profile, Wrong};
use crate::seal::Connective;
use crate::session::{Lowered, Refused, Session};
use crate::words::{Depends, Truth};

/// How many levels of predicates a condition and the macros in it may make before
/// the rest is a box. A module may nest 400 deep, but checking one recurses for
/// each level, and a 1 MB stack of a debug build holds about 24 of these.
const MAX_NEST: usize = 20;

/// How many macros one condition may expand. Macros that call each other twice
/// double with each level.
const MAX_EXPANSIONS: usize = 2_000;

/// What a rule gives beside its condition.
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
    let mut work = Work {
        session: Session::new(profile, query),
        definitions,
        catalog: Catalog::cached(),
        expanding: Vec::new(),
        expansions: 0,
    };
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
        work.outline(&ast, text);
        work.predicate(&ast, text, 0)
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
    work.session.finish(plan)
}

/// A text that spans are into, and how far on the spans are.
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

    /// The text of a part of the tree.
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
}

/// The parts of a chain of one connective, whatever its parentheses, in their
/// order.
fn chain(of: &Expr) -> Vec<&Expr> {
    let all = matches!(of, Expr::And(..));
    let mut parts = Vec::new();
    let mut rest = vec![of];
    while let Some(next) = rest.pop() {
        match next {
            Expr::And(children, _) if all => rest.extend(children.iter().rev()),
            Expr::Or(children, _) if !all => rest.extend(children.iter().rev()),
            part => parts.push(part),
        }
    }
    parts
}

impl<'q> Work<'q> {
    /// Says to the session which connectives the query writes.
    fn outline(&mut self, of: &Expr, text: Text<'_>) {
        match of {
            Expr::And(..) | Expr::Or(..) => {
                let what = if matches!(of, Expr::And(..)) {
                    Connective::All
                } else {
                    Connective::Any
                };
                let parts = chain(of);
                let at: Vec<ByteSpan> = parts.iter().map(|p| text.span(p.span())).collect();
                self.session.connective(text.span(of.span()), what, &at);
                for part in parts {
                    self.outline(part, text);
                }
            }
            Expr::Not(part, at) => {
                let of = [text.span(part.span())];
                self.session
                    .connective(text.span(*at), Connective::Not, &of);
                self.outline(part, text);
            }
            _ => {}
        }
    }

    /// A part of a condition as a predicate, with its place.
    fn predicate(&mut self, of: &Expr, text: Text<'_>, depth: usize) -> Predicate {
        let at = text.span(of.span());
        if depth >= MAX_NEST {
            let part = Argument::Of(Term::text(text.of(of.span())));
            return self.boxed("condition", Why::Unsupported, vec![part], None, at);
        }
        let made = match of {
            Expr::And(..) | Expr::Or(..) => {
                let parts = chain(of)
                    .into_iter()
                    .map(|part| self.predicate(part, text, depth + 1))
                    .collect();
                if matches!(of, Expr::And(..)) {
                    Predicate::all(parts)
                } else {
                    Predicate::some_of(parts)
                }
            }
            Expr::Not(part, _) => {
                let inner_at = text.span(part.span());
                // A `not` is two levels of the module: it and its `settle`.
                let inner = self.predicate(part, text, depth + 2);
                let inner =
                    Predicate::settle(inner).at(self.session.place(inner_at), self.session.via());
                Predicate::not(inner)
            }
            Expr::Identifier(name, _) => return self.name(name, at, depth),
            Expr::Unary { left, .. } => return self.exists(left, text, at),
            Expr::Binary {
                left, op, right, ..
            } => return self.binary(left, op, right, text, at),
            _ => {
                let part = Argument::Of(Term::text(text.of(of.span())));
                return self.boxed("condition", Why::Unsupported, vec![part], None, at);
            }
        };
        made.at(self.session.place(at), self.session.via())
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

    fn boxed_as(&mut self, of: Boxed, at: ByteSpan) -> Predicate {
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
        let made = self.predicate(&ast, text, depth + 1);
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
            let Some(written) = written(exception) else {
                continue;
            };
            self.session.enter(&exception.name, all, "rule");
            let at = self.session.place(all);
            let inner = match opentide_falco::condition(&written) {
                Ok((ast, 0)) => {
                    let text = Text {
                        text: &written,
                        shift: 0,
                    };
                    self.predicate(&ast, text, 3)
                }
                // Falco refuses the rule.
                _ => {
                    let part = vec![Argument::Of(Term::text(&written))];
                    self.boxed("exceptions", Why::Closed, part, None, all)
                }
            };
            let inner = Predicate::settle(inner).at(at, self.session.via());
            made.push(Predicate::not(inner).at(at, self.session.via()));
            self.session.leave();
        }
        made
    }

    fn truth_of_nothing(&mut self, at: ByteSpan) -> Predicate {
        Predicate::literal(Truth::False).at(self.session.place(at), self.session.via())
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

/// The text Falco's `build_rule_exception_infos` makes of an exception; `None`
/// where it adds nothing to the condition.
fn written(exception: &Exception) -> Option<String> {
    let fields = exception.fields.as_ref()?;
    let comps = match &exception.comps {
        Some(Strs::One(of)) => vec![of.clone()],
        Some(Strs::Many(of)) => of.clone(),
        None => match fields {
            Strs::One(_) => vec!["in".to_owned()],
            Strs::Many(of) => vec!["=".to_owned(); of.len()],
        },
    };
    let takes_list =
        |comp: &str| comp.contains(' ') || matches!(comp, "in" | "pmatch" | "intersects");
    match fields {
        Strs::One(field) => {
            let values: Vec<String> = exception
                .values
                .iter()
                .filter_map(scalar)
                .map(quoted)
                .collect();
            let comp = comps.first()?;
            (!values.is_empty()).then(|| format!("({field} {comp} ({}))", values.join(", ")))
        }
        Strs::Many(fields) => {
            let mut rows = Vec::new();
            for row in &exception.values {
                let Item::List(items) = row else {
                    return None;
                };
                if items.len() != fields.len() || comps.len() != fields.len() {
                    return None;
                }
                let checks: Vec<String> = fields
                    .iter()
                    .zip(&comps)
                    .zip(items)
                    .map(|((field, comp), item)| {
                        let value = match item {
                            Item::List(of) => {
                                let of: Vec<String> =
                                    of.iter().filter_map(scalar).map(quoted).collect();
                                format!("({})", of.join(", "))
                            }
                            Item::Scalar(of) if takes_list(comp) => {
                                if of.starts_with('(') {
                                    of.clone()
                                } else {
                                    format!("({of})")
                                }
                            }
                            Item::Scalar(of) => quoted(of),
                        };
                        format!("{field} {comp} {value}")
                    })
                    .collect();
                rows.push(format!("({})", checks.join(" and ")));
            }
            (!rows.is_empty()).then(|| format!("({})", rows.join(" or ")))
        }
    }
}
