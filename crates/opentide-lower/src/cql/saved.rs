//! Saved searches: `$name()` stands for the stages of a query that the context
//! gives.
//!
//! Every call is written out before anything is lowered: the text of the saved
//! search, with the arguments of the call in the place of its parameters. So
//! each call has a text and a tree of its own. The writing reads the parser's
//! tree; what is lowered of the written text is its plain tree.
//!
//! `saved_step` lowers the plain tree and is to be proved; the writing is driven
//! from `rowan` trees.
//!
//! Verus: pending #5245

use std::collections::BTreeMap;

use opentide_core::ByteSpan;
use opentide_cql::ast;
use opentide_cql::reading::{self, Step, span, text, unquote};
use opentide_cql::{SyntaxKind, SyntaxNode};
use opentide_parse::ast::AstNode;

use crate::form::{Predicate, Why};
use crate::words::Truth;

use vstd::prelude::*;

use super::{Flow, Lowerer};

/// What a query is lowered with beside its text.
#[derive(Debug, Clone, Default)]
pub struct Definitions {
    /// The text of each saved search, by the name a call writes after the `$`,
    /// without the quotes of a quoted name.
    pub saved_searches: BTreeMap<String, String>,
}

/// The most saved searches that call each other.
const NEST: usize = 6;
/// The most calls that are written out. Saved searches that call each other
/// twice double with each level.
const CALLS: usize = 64;
/// The most text that all calls of a query are written out to.
const TEXT: usize = 1 << 17;

/// The calls in one text, by where each starts: what each was written out to,
/// or why it was not.
pub(super) type Calls = BTreeMap<usize, Result<usize, Why>>;

/// One call, written out.
pub(super) struct Expansion {
    name: String,
    pub text: String,
    pub steps: Vec<Step>,
    pub calls: Calls,
    /// Whether all its stages are `defineTable()`.
    tables: bool,
    /// What tells a place in this text from one in another.
    base: usize,
}

/// Every call of a query, written out.
#[verus_verify(external_body)]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Default)]
pub(super) struct Saved {
    pub all: Vec<Expansion>,
    /// The calls of the query itself.
    pub query: Calls,
    /// The values each call gives, without their quotes, by the key of the
    /// stage that would start where the call does.
    pub given: BTreeMap<usize, Vec<String>>,
}

impl Saved {
    /// The calls of a query, and those of what they call.
    pub(super) fn of(query: &str, tree: &SyntaxNode, definitions: &Definitions) -> Self {
        let mut writer = Writer {
            definitions,
            all: Vec::new(),
            calling: Vec::new(),
            calls: 0,
            written: 0,
            base: query.len() + 1,
            given: BTreeMap::new(),
        };
        let query = writer.calls(query, tree, 0);
        Self {
            all: writer.all,
            query,
            given: writer.given,
        }
    }

    /// Whether the query or a text written out for it has this in it.
    pub(super) fn mentions(&self, what: &str) -> bool {
        self.any(|text| text.contains(what))
    }

    /// Whether the text of one of them is such a text.
    pub(super) fn any(&self, is: impl Fn(&str) -> bool) -> bool {
        self.all.iter().any(|one| is(&one.text))
    }
}

struct Writer<'d> {
    definitions: &'d Definitions,
    all: Vec<Expansion>,
    calling: Vec<String>,
    calls: usize,
    written: usize,
    base: usize,
    given: BTreeMap<usize, Vec<String>>,
}

impl Writer<'_> {
    /// The calls in a text, whose places [`Lowerer::stage_key`] tells from
    /// those of another by `key`.
    fn calls(&mut self, of: &str, tree: &SyntaxNode, key: usize) -> Calls {
        let calls = tree.descendants().filter_map(ast::SavedQuery::cast);
        let mut out = Calls::new();
        for call in calls {
            let at = span(call.syntax()).start;
            let mut values = Vec::new();
            for argument in call.saved_query_arguments() {
                if let Some(value) = argument.value() {
                    values.push(unquote(text(of, value.syntax())));
                }
            }
            self.given.insert(key + at, values);
            out.insert(at, self.call(of, &call));
        }
        out
    }

    fn call(&mut self, of: &str, call: &ast::SavedQuery) -> Result<usize, Why> {
        let name = call.name().ok_or(Why::Unsupported)?;
        let name = unquote(text(of, name.syntax()));
        let definitions = self.definitions;
        let Some(definition) = definitions.saved_searches.get(&name) else {
            return Err(Why::Unresolved);
        };
        // A saved search that calls itself has no end.
        if self.calling.contains(&name) {
            return Err(Why::Closed);
        }
        if self.calling.len() >= NEST || self.calls >= CALLS {
            return Err(Why::Unsupported);
        }
        self.calls += 1;
        let arguments = arguments(of, call).ok_or(Why::Unsupported)?;
        let room = TEXT.saturating_sub(self.written);
        let written = substitute(definition, &arguments, room).ok_or(Why::Unsupported)?;
        self.written += written.len();
        let (tree, parse) = opentide_cql::parser::parse(&written);
        if !parse.errors.is_empty() {
            return Err(Why::Unsupported);
        }
        let steps = reading::pipeline(&written, &tree)
            .map(|p| p.steps)
            .unwrap_or_default();
        if steps.is_empty() {
            return Err(Why::Unsupported);
        }
        let tables = only_tables(&written, &tree);
        let base = self.base;
        self.base += written.len() + 1;
        self.calling.push(name.clone());
        let calls = self.calls(&written, &tree, base);
        self.calling.pop();
        self.all.push(Expansion {
            name,
            text: written,
            steps,
            calls,
            tables,
            base,
        });
        Ok(self.all.len() - 1)
    }
}

/// Whether every stage of a text is a call written `defineTable`.
fn only_tables(of: &str, tree: &SyntaxNode) -> bool {
    let Some(pipeline) = ast::SourceFile::cast(tree.clone()).and_then(|f| f.pipeline()) else {
        return false;
    };
    pipeline.steps().all(|step| match step {
        ast::Step::FunctionCall(call) => call
            .name()
            .is_some_and(|n| text(of, n.syntax()) == "defineTable"),
        _ => false,
    })
}

/// The text each argument of a call gives its parameter.
fn arguments(of: &str, call: &ast::SavedQuery) -> Option<BTreeMap<String, String>> {
    let mut out = BTreeMap::new();
    for argument in call.saved_query_arguments() {
        let name = unquote(text(of, argument.name()?.syntax()));
        if out
            .insert(name, value(text(of, argument.value()?.syntax())))
            .is_some()
        {
            return None;
        }
    }
    Some(out)
}

/// What an argument, or a default, puts in the place of its parameter. Its page
/// says that values are strings, so one without quotes gets them, a number too:
/// it would else be read as a field, an operator or a number.
fn value(written: &str) -> String {
    // A string, an array, or a parameter of the search that calls.
    if written.starts_with(['"', '[', '?']) {
        written.to_owned()
    } else {
        format!("\"{}\"", written.replace('\\', "\\\\").replace('"', "\\\""))
    }
}

/// The text of a saved search with what each parameter stands for in its place:
/// the argument of the call, or else the default it declares. A parameter with
/// neither stays, and is read as the query's own are.
///
/// `None` when the saved search does not parse, or the text passes `room`.
fn substitute(
    definition: &str,
    arguments: &BTreeMap<String, String>,
    room: usize,
) -> Option<String> {
    if definition.len() > room {
        return None;
    }
    let (tree, parse) = opentide_cql::parser::parse(definition);
    if !parse.errors.is_empty() {
        return None;
    }
    let parameters: Vec<ast::QueryParameter> = tree
        .descendants()
        .filter(|n| n.kind() == SyntaxKind::QUERY_PARAMETER)
        .filter_map(ast::QueryParameter::cast)
        .collect();
    let name = |of: &ast::QueryParameter| {
        let name = of.name()?;
        Some(unquote(text(definition, name.syntax())))
    };
    let default =
        |of: &ast::QueryParameter| Some(value(text(definition, of.default()?.value()?.syntax())));
    let mut defaults: BTreeMap<String, String> = BTreeMap::new();
    for parameter in &parameters {
        if let Some(value) = default(parameter) {
            defaults.entry(name(parameter)?).or_insert(value);
        }
    }
    // An argument that nothing takes is not said to be ignored.
    let mut names = parameters.iter().filter_map(name).collect::<Vec<_>>();
    names.sort_unstable();
    if arguments.keys().any(|a| names.binary_search(a).is_err()) {
        return None;
    }
    let mut out = String::new();
    let mut from = 0;
    for parameter in &parameters {
        let name = name(parameter)?;
        let with = arguments
            .get(&name)
            .cloned()
            .or_else(|| default(parameter))
            .or_else(|| defaults.get(&name).cloned());
        let Some(with) = with else { continue };
        let at = span(parameter.syntax());
        out.push_str(definition.get(from..at.start)?);
        out.push_str(&with);
        from = at.end;
        if out.len() > room {
            return None;
        }
    }
    out.push_str(definition.get(from..)?);
    (out.len() <= room).then_some(out)
}

impl Lowerer<'_> {
    /// A stage that calls a saved search: the stages of that search.
    pub(super) fn saved_step(&mut self, at: ByteSpan, flow: &mut Flow) {
        let saved: &Saved = self.saved;
        let index = *self.calls.get(&at.start).unwrap_or(&Err(Why::Unsupported));
        let one = index.and_then(|i| saved.all.get(i).ok_or(Why::Unsupported));
        let one = match one {
            Ok(one) if self.depth < super::DEPTH / 2 => one,
            Ok(_) => return self.opaque(flow, at, "saved search", Why::Unsupported),
            Err(why) => return self.opaque(flow, at, "saved search", why),
        };
        self.s.used(format!("saved_search::{}", one.name));
        self.s.enter(&one.name, at, "saved search");
        let outer = (self.query, self.calls, self.base);
        self.query = &one.text;
        self.calls = &one.calls;
        self.base = one.base;
        self.depth += 1;
        self.stages(&one.steps, flow);
        self.depth -= 1;
        (self.query, self.calls, self.base) = outer;
        // A table makes no rows, and the call is a stage of the query.
        if one.tables {
            let all = self.at(Predicate::literal(Truth::True), at);
            self.node(flow, at, |plan| plan.filter(all));
        }
        self.s.leave();
    }
}
