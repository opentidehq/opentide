//! Saved searches: `$name()` stands for the stages of a query that the context
//! gives.
//!
//! Every call is written out before anything is lowered: the text of the saved
//! search, with the arguments of the call in the place of its parameters. So
//! each call has a text and a tree of its own. The writing reads the parser's
//! tree; what is lowered of the written text is its plain tree.
//!
//! `saved_entry` lowers the plain tree and is proved; the writing is driven
//! from `rowan` trees, and what it gives for a call (`expansion`) is trusted.

use std::collections::BTreeMap;

use opentide_core::ByteSpan;
use opentide_cql::ast;
use opentide_cql::reading::{self, Stage as Written, Step, span, text, unquote};
use opentide_cql::{SyntaxKind, SyntaxNode};
use opentide_parse::ast::AstNode;

use crate::form::Why;

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Text;
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::BoxRows;

#[cfg(verus_keep_ghost)]
use super::flow::branches::lemma_after_another_piped;
#[cfg(verus_keep_ghost)]
use super::flow::chain::{lemma_behind_closed, lemma_has_all_then};
#[cfg(verus_keep_ghost)]
use super::flow::{Stage, behind};
#[cfg(verus_keep_ghost)]
use super::lemma_told_text;
#[cfg(verus_keep_ghost)]
use super::stages::read::boxes::{all_box, left_open};
#[cfg(verus_keep_ghost)]
use super::stages::read::branches::{chain_tried, piped, pipeline_reads};
#[cfg(verus_keep_ghost)]
use super::stages::read::calls::is_box;
#[cfg(verus_keep_ghost)]
use super::stages::read::chain::{one_after_another, reads_chain, step_means};
#[cfg(verus_keep_ghost)]
use super::stages::read::kept_order::{chain_keeps_order, saved_keeps_order, stages_tried};
#[cfg(verus_keep_ghost)]
use super::stages::read::saved::{saved_means, saved_search};
#[cfg(verus_keep_ghost)]
use super::steps::staged;
use super::{DEPTH, Flow, Lowerer};
#[cfg(verus_keep_ghost)]
use crate::told::plans::has_all;

/// What a query is lowered with beside its text.
#[verus_verify(external_body)]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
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

#[verus_verify]
impl Saved {
    /// The calls of the query itself.
    // unproved(library): it is a field of what no proof looks into, and claims nothing
    #[verus_verify(external_body)]
    pub(super) fn of_query(&self) -> &Calls {
        &self.query
    }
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
            base: query.len(),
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
        let base = self.base;
        self.base += written.len();
        self.calling.push(name.clone());
        let calls = self.calls(&written, &tree, base);
        self.calling.pop();
        self.all.push(Expansion {
            name,
            text: written,
            steps,
            calls,
            base,
        });
        Ok(self.all.len() - 1)
    }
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

/// A saved search that a call stands for, written out.
#[verus_verify]
pub(super) struct Called<'a> {
    /// What the context calls it.
    pub name: &'a str,
    /// The text, with the arguments of the call in the place of its parameters.
    pub text: &'a str,
    /// Its stages, as that text is read.
    pub steps: &'a [Step],
    /// The calls in that text.
    pub calls: &'a Calls,
    /// What tells a place in that text from one in another.
    pub base: usize,
}

#[verus_verify]
impl<'q> Lowerer<'q> {
    /// The saved search that the call at `at` of a text stands for, written out: or why there
    /// is none. `calls` are the calls of that text. What it claims is the one thing the
    /// meaning names ([`saved_search`]): the text and the stages of the context's search, with
    /// the arguments of the call in it, and that there is none where the context has no search
    /// of that name.
    // unproved(library): it looks the call up in what the context gave
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        ensures
            r matches Ok(one) ==> saved_search(query@, at) matches Some((text, body))
                && text == one.text@ && body.steps@ == one.steps@,
            r matches Err(why) ==> why is Unresolved ==> saved_search(query@, at) is None,
    )]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(unused_variables, reason = "the text is what the proof speaks of")
    )]
    pub(super) fn expansion(
        &self,
        query: &str,
        calls: &Calls,
        at: ByteSpan,
    ) -> Result<Called<'q>, Why> {
        let saved: &'q Saved = self.saved;
        let index = *calls.get(&at.start).unwrap_or(&Err(Why::Unsupported));
        let one = index.and_then(|i| saved.all.get(i).ok_or(Why::Unsupported))?;
        Ok(Called {
            name: &one.name,
            text: &one.text,
            steps: &one.steps,
            calls: &one.calls,
            base: one.base,
        })
    }

    /// No lookup file is meant where the name of a table is read that a saved search defines
    /// whose call is a box.
    #[verus_spec(
        ensures
            final(self).query == old(self).query,
            final(self).depth == old(self).depth,
            final(self).plans() == old(self).plans(),
    )]
    fn shadow_tables(&mut self, steps: &[Step], at: ByteSpan) {
        let mut next = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                next <= steps@.len(),
                self.query == old(self).query,
                self.depth == old(self).depth,
                self.plans() == old(self).plans(),
            decreases steps@.len() - next,
        ))]
        while next < steps.len() {
            let step = &steps[next];
            next += 1;
            let Written::Call(call) = &step.is else {
                continue;
            };
            if call.name.as_str() == "defineTable" {
                self.shadow_table(call, at);
            }
        }
    }

    /// What the context is told a saved search was read.
    // unproved(library): `format!`; it claims nothing
    #[verus_verify(external_body)]
    fn saved_name(name: &str) -> String {
        format!("saved_search::{name}")
    }

    /// A stage that calls a saved search: the stages of that search, over all the events,
    /// lowered as the text it was written out to; a box where the context has none, or it
    /// is too deep. One of `defineTable()` stages alone makes its tables and passes every
    /// event on.
    #[verus_spec(
        requires
            crate::cql::steps::pending_holds(),
            old(flow).told(old(self).query@, old(self).plans()),
            staged(*old(flow)),
        ensures
            final(self).query == old(self).query,
            final(self).depth == old(self).depth,
            has_all(final(self).plans(), old(self).plans()),
            final(flow).told(final(self).query@, final(self).plans()),
            staged(*final(flow)),
            exists|s: Stage|
                (saved_means(old(self).query@, old(flow).cols.layout(), at, old(self).depth as nat, s, final(flow).cols.layout())
                    || is_box(s))
                    && final(flow).may() == #[trigger] behind(old(flow).may(), s)
                    && saved_keeps_order(old(self).query@, old(self).depth as nat, at, s, old(flow).cols.kept().2, final(flow).cols.kept().2),
    )]
    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    pub(in crate::cql) fn saved_entry(&mut self, at: ByteSpan, flow: &mut Flow) {
        proof_decl! {
            let ghost was = *flow;
            let ghost first = self.plans();
            let ghost outer = self.query@;
            let ghost depth = self.depth as nat;
        }
        let lost = flow.cols.lost;
        let looked = self.expansion(self.query, self.calls, at);
        match looked {
            Ok(one) => {
                if self.depth < DEPTH / 2 {
                    let used = Self::saved_name(one.name);
                    self.s.used(used);
                    self.s.enter(one.name, at, "saved search");
                    let (query, calls, base) = (self.query, self.calls, self.base);
                    self.query = one.text;
                    self.calls = one.calls;
                    self.base = one.base;
                    self.depth += 1;
                    proof_decl! { let ghost between = self.plans(); }
                    proof! {
                        lemma_told_text(was, outer, one.text@, between);
                    }
                    self.stages(one.steps, flow);
                    self.depth -= 1;
                    self.query = query;
                    self.calls = calls;
                    self.base = base;
                    proof_decl! { let ghost inner = *flow; let ghost made = self.plans(); }
                    proof! {
                        lemma_told_text(inner, one.text@, outer, made);
                    }
                    self.s.leave();
                    proof! {
                        let said = choose|said: Seq<Stage>|
                            #![trigger one_after_another(was.may(), said)]
                            reads_chain(
                                step_means(one.text@, depth + 1),
                                was.cols.layout(),
                                one.steps@,
                                said,
                                flow.cols.layout(),
                            ) && flow.may() == one_after_another(was.may(), said)
                                && chain_keeps_order(one.text@, depth + 1, one.steps@, said, was.cols.kept().2, flow.cols.kept().2);
                        lemma_after_another_piped(was.may(), said);
                        let s = piped(said);
                        assert(flow.may() == behind(was.may(), s));
                        let (text, body) = saved_search(outer, at)->0;
                        assert(chain_tried(said, flow.cols.layout()));
                        assert(pipeline_reads(text, depth, was.cols.layout(), body, s));
                        assert(saved_means(outer, was.cols.layout(), at, depth, s, flow.cols.layout()));
                        assert(stages_tried(said));
                        assert(saved_keeps_order(outer, depth, at, s, was.cols.kept().2, flow.cols.kept().2));
                        lemma_has_all_then(first, between, made);
                    }
                    return;
                }
                self.shadow_tables(one.steps, at);
                self.opaque(flow, at, "saved search", Why::Unsupported);
            }
            Err(why) => self.opaque(flow, at, "saved search", why),
        }
        proof! {
            let s = all_box("saved search"@);
            lemma_behind_closed(was.may(), s);
            assert(is_box(s)) by {
                assert(s == left_open("saved search"@, BoxRows::Any, None::<Set<Text>>));
            }
            assert(flow.may() == behind(was.may(), s));
            assert(has_all(self.plans(), first));
        }
        self.stays_lost(flow, lost);
    }
}
