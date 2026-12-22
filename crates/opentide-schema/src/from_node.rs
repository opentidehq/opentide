//! The structural conversion (UC-1.2, #808): a model built from the YAML node
//! tree ([`crate::tree`], read from [`crate::node`]) with every structural
//! error collected, each with its field path and position.
//!
//! serde stops at the first error; the CLI reports every error of an object
//! at once. `#[derive(FromNode)]` (`opentide-schema-derive`) writes
//! [`FromNode`] for a model from the serde attributes it already has
//! (`rename`, `alias`, `default`, `deny_unknown_fields`), so the field names,
//! the aliases and the closure are written once. serde keeps the happy path
//! and serialisation.
//!
//! - **Types are the declared ones.** A string field takes a string, an
//!   integer field an integer, a boolean field `true` or `false`; a number
//!   field takes an integer or a float. Nothing is coerced: `"42"` is not an
//!   integer and `"yes"` is not a boolean, as the generated JSON Schemas say.
//! - **Order.** Fields in declaration order (a missing field where it is
//!   declared), then the keys no field takes, in the document's order: an
//!   unknown key (`unknown_key`) or a key that is not a string
//!   (`invalid_mapping_key`).
//! - **Names.** The serialised name is looked up first, then each serde
//!   `alias`; a second one present is an unknown key.
//! - **Unions** (`#[from_node(union)]`): the first member that takes the
//!   value. When none does, the errors of the member whose [`Shape`] fits
//!   the value (a list for a list member, a mapping for a model), at their
//!   own paths; when no member's shape fits, one error at the value's path
//!   naming what the union accepts ("expected a string or a list of
//!   strings").
//! - **Paths**: keys, list indexes, `[key]` for a mapping key of the wrong
//!   type; a key that is not a string is written as YAML writes it (`true`,
//!   `12`).
//!
//! The messages are the engine's own ([`messages`]): the CLI, the language
//! server and MCP print them. The Python SDK's `ValidationError.errors()`
//! reports the SDK's own `msg` text, rendered from the error's code and
//! context in the Python binding (`bindings/python/src/models/error_types.rs`). Constraints (garde, with the
//! [`crate::Pins`] context) run after a successful conversion: [`validate`].

use std::collections::BTreeMap;

use vstd::prelude::*;

use crate::error::{ErrorKind, ExpectedType, PathSegment, SchemaError, ValueRule};
use crate::node::{Document, Mark};
use crate::pins::Pins;
use crate::tree::{Entries, Node, NodeRef, Value};

/// The messages the engine reports for the errors it names by kind: its own
/// words, one per code. A host that words them differently (the Python SDK's
/// `ValidationError.errors()`) maps from these in the Python binding (`bindings/python/src/models/error_types.rs`).
pub mod messages {
    /// `missing_field`.
    pub const FIELD_REQUIRED: &str = "missing required field";
    /// `unknown_key`.
    pub const EXTRA_FORBIDDEN: &str = "unknown field";
    /// `invalid_mapping_key`: a mapping key that is not a string, on a model.
    pub const INVALID_KEY: &str = "keys must be strings";
    /// `expected_string`.
    pub const STRING_TYPE: &str = "expected a string";
    /// `expected_integer`.
    pub const INT_TYPE: &str = "expected an integer";
    /// `expected_number`.
    pub const FLOAT_TYPE: &str = "expected a number";
    /// `expected_bool`.
    pub const BOOL_TYPE: &str = "expected a boolean";
    /// `expected_list`.
    pub const LIST_TYPE: &str = "expected a list";
    /// `expected_mapping`.
    pub const DICT_TYPE: &str = "expected a mapping";
    /// `unparsable_integer`.
    pub const INT_TEXT: &str = "expected an integer, found text";
    /// `text_too_short`: a string that must not be empty.
    pub const NOT_EMPTY: &str = "must not be empty";
    /// `not_greater`: a number that must be above 0.
    pub const ABOVE_ZERO: &str = "must be greater than 0";
    /// `below_minimum`: a number that must be 0 or more.
    pub const ZERO_OR_MORE: &str = "must be 0 or more";
    /// `not_a_literal`: the literal `true`.
    pub const EXPECTED_TRUE: &str = "expected true";

    /// `a` or `an` for `noun`, by its first letter: `a Rule`, `an
    /// ObjectMetadata`.
    pub fn article(noun: &str) -> &'static str {
        if noun.starts_with(['a', 'e', 'i', 'o', 'u', 'A', 'E', 'I', 'O', 'U']) {
            "an"
        } else {
            "a"
        }
    }

    /// `expected_model`, for the class `class_name`: `expected a Rule
    /// mapping`.
    pub fn model_type(class_name: &str) -> String {
        format!("expected {} {class_name} mapping", article(class_name))
    }

    /// `expected_instance`, for the class `class_name`.
    pub fn instance_of(class_name: &str) -> String {
        format!("expected {} {class_name}", article(class_name))
    }

    /// `not_a_literal`, `not_a_member`: `expected` is [`expected`]'s list.
    pub fn expected_value(expected: &str) -> String {
        format!("expected {expected}")
    }

    /// `too_few_items`: a list that needs at least one item.
    pub fn at_least_one_item(found: usize) -> String {
        format!("needs at least 1 item, found {found}")
    }

    /// `pattern_mismatch`: the pattern as written, in double quotes.
    pub fn pattern(pattern: &str) -> String {
        format!("must match the pattern \"{pattern}\"")
    }

    /// The expected values, in double quotes: `"a"`, `"a" or "b"`, `"a", "b"
    /// or "c"` (`not_a_literal`, `not_a_member`).
    pub fn expected(values: &[&str]) -> String {
        let quoted: Vec<String> = values.iter().map(|value| format!("\"{value}\"")).collect();
        match quoted.split_last() {
            None => String::new(),
            Some((last, [])) => last.clone(),
            Some((last, rest)) => format!("{} or {last}", rest.join(", ")),
        }
    }
}

/// How much work one conversion may do: one unit per child read (a list's
/// item, a mapping's entry, a model's field present) and per error. Far above
/// any real file (the largest of the test corpora takes 239), far below what a
/// tree of nested aliases can demand. A list of models costs each item and
/// each field present: 20 000 items of three fields take 100 002 units.
#[verus_verify]
pub const BUDGET: usize = 100_000;

/// What [`Budget::tick`] says of one unit of work.
#[verus_verify]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Tick {
    /// A unit was left: do the work.
    Work,
    /// The budget is spent, and its `Limit` error reported already: stop.
    Stop,
    /// The budget is spent, the first time it is asked: stop, and report
    /// [`ErrorKind::Limit`] now.
    StopNow,
}

/// The work a conversion has left, out of [`BUDGET`], and whether it ran
/// out. A trial conversion (a union member) works on a copy, which
/// [`Budget::absorb`] folds back.
///
/// Proved with Verus (#2625): the work spent never decreases and never
/// passes [`BUDGET`]; each `Work` of [`Budget::tick`] spends exactly one
/// unit, so a budget says `Work` at most [`BUDGET`] times; absorbing a trial
/// keeps the more spent of the two, so the work of a trial (a copy, ticked,
/// then absorbed before the next copy is made) is the caller's; and once the
/// units are spent every tick says stop, `StopNow` (the one `Limit` error)
/// exactly once. [`Context::child`] reads a child only on a `Work`, so a
/// conversion reads at most [`BUDGET`] children.
#[verus_verify]
#[derive(Debug, Clone, Copy)]
pub struct Budget {
    remaining: usize,
    stopped: bool,
}

#[verus_verify]
impl Budget {
    /// A conversion's whole budget: no work done.
    #[verus_spec(r => ensures r.spent() == 0, !r.stopped())]
    pub const fn new() -> Self {
        Self {
            remaining: BUDGET,
            stopped: false,
        }
    }

    /// A budget with `remaining` units left, at most [`BUDGET`].
    #[cfg(test)]
    #[verus_spec(r => ensures !r.stopped())]
    const fn left(remaining: usize) -> Self {
        let remaining = if remaining < BUDGET {
            remaining
        } else {
            BUDGET
        };
        Self {
            remaining,
            stopped: false,
        }
    }

    /// The units left.
    #[verus_spec(r => ensures r == BUDGET - self.spent())]
    pub const fn remaining(self) -> usize {
        proof! {
            use_type_invariant(self);
        }
        self.remaining
    }

    /// Whether the budget ran out and its `Limit` error was reported.
    #[verus_spec(r => ensures r == self.stopped())]
    pub const fn is_stopped(self) -> bool {
        self.stopped
    }

    /// Counts one unit of work: `Work` while a unit is left; once they are
    /// spent, a stop, `StopNow` the first time.
    #[verus_spec(r =>
        ensures
            (r == Tick::Work) == (old(self).spent() < BUDGET),
            r == Tick::Work ==> final(self).spent() == old(self).spent() + 1
                && final(self).stopped() == old(self).stopped(),
            r != Tick::Work ==> final(self).spent() == BUDGET && final(self).stopped(),
            (r == Tick::StopNow) == (old(self).spent() == BUDGET && !old(self).stopped()),
            old(self).spent() <= final(self).spent() <= BUDGET,
    )]
    pub fn tick(&mut self) -> Tick {
        proof! {
            use_type_invariant(&*self);
        }
        if self.remaining == 0 {
            if self.stopped {
                return Tick::Stop;
            }
            self.stopped = true;
            return Tick::StopNow;
        }
        self.remaining -= 1;
        Tick::Work
    }

    /// Takes the work a trial conversion did from a copy of this budget:
    /// the larger of the two spent, stopped if either is; `true` when the
    /// trial stopped and this budget had not, so its `Limit` is reported now.
    #[verus_spec(stops_now =>
        ensures
            final(self).spent() == (if old(self).spent() < trial.spent() {
                trial.spent()
            } else {
                old(self).spent()
            }),
            final(self).stopped() == (old(self).stopped() || trial.stopped()),
            stops_now == (trial.stopped() && !old(self).stopped()),
            old(self).spent() <= final(self).spent() <= BUDGET,
    )]
    pub fn absorb(&mut self, trial: Self) -> bool {
        proof! {
            use_type_invariant(&*self);
            use_type_invariant(trial);
        }
        if trial.remaining < self.remaining {
            self.remaining = trial.remaining;
        }
        if trial.stopped && !self.stopped {
            self.stopped = true;
            return true;
        }
        false
    }
}

/// The nodes a walk over a node tree may still enter, out of its limit: the
/// visit budget of the walks that read a whole tree, every alias expanded
/// (`configuration::repr::node`, `AsData`'s `Serialize`,
/// `configuration::merge::to_json`).
///
/// Proved with Verus (#2625): the nodes entered never pass the limit, and
/// never decrease; [`Visits::enter`] says yes exactly while one is left,
/// counting it, and no once the limit is reached, counting nothing. Each walk
/// enters a node only on a yes, and stops its siblings and ancestors on a no,
/// so it enters at most `limit` nodes and is refused at most once.
#[verus_verify]
#[derive(Debug, Clone, Copy)]
pub struct Visits {
    left: u64,
    limit: u64,
}

#[verus_verify]
impl Visits {
    /// A walk that may enter `limit` nodes, none entered yet.
    #[verus_spec(r => ensures r.entered() == 0, r.limit() == limit)]
    pub const fn new(limit: u64) -> Self {
        Self { left: limit, limit }
    }

    /// Enters one node: `true` while the limit is not reached, counting it;
    /// `false` once it is, counting nothing, so the walk stops there.
    #[verus_spec(r =>
        ensures
            r == (old(self).entered() < old(self).limit()),
            r ==> final(self).entered() == old(self).entered() + 1,
            !r ==> final(self).entered() == old(self).entered(),
            final(self).limit() == old(self).limit(),
            old(self).entered() <= final(self).entered() <= final(self).limit(),
    )]
    pub fn enter(&mut self) -> bool {
        proof! {
            use_type_invariant(&*self);
        }
        if self.left == 0 {
            return false;
        }
        self.left -= 1;
        true
    }

    /// The nodes entered so far: never past [`Visits::limit_count`].
    #[verus_spec(r => ensures r == self.entered(), r <= self.limit())]
    pub const fn entered_count(self) -> u64 {
        proof! {
            use_type_invariant(self);
        }
        self.limit - self.left
    }

    /// The most nodes the walk may enter.
    #[verus_spec(r => ensures r == self.limit())]
    pub const fn limit_count(self) -> u64 {
        self.limit
    }
}

// The contract: what the code above is proved against. Ghost only, erased from a normal build.
verus! {

impl Budget {
    /// The units of work done so far: never past [`BUDGET`].
    pub closed spec fn spent(self) -> nat {
        (BUDGET - self.remaining) as nat
    }

    /// Whether the budget ran out and its `Limit` error was reported.
    pub closed spec fn stopped(self) -> bool {
        self.stopped
    }

    /// At most [`BUDGET`] units are left, and none once stopped.
    #[verifier::type_invariant]
    spec fn within(self) -> bool {
        self.remaining <= BUDGET && (self.stopped ==> self.remaining == 0)
    }
}

impl Visits {
    /// The nodes entered so far.
    pub closed spec fn entered(self) -> nat {
        (self.limit - self.left) as nat
    }

    /// The most nodes the walk may enter.
    pub closed spec fn limit(self) -> nat {
        self.limit as nat
    }

    /// Never more left than the limit.
    #[verifier::type_invariant]
    spec fn within(self) -> bool {
        self.left <= self.limit
    }
}

} // verus!

impl Visits {
    /// The visit budget of a walk from `node`: its tree's
    /// [`Node::expansion_bound`], at least every node the walk can meet (for a
    /// loaded document the loader's cap), so no tree a loader or a builder made
    /// is cut short.
    pub fn for_node(node: Node<'_>) -> Self {
        Self::new(node.expansion_bound())
    }
}

impl Default for Budget {
    /// A full budget: [`Budget::new`].
    fn default() -> Self {
        Self::new()
    }
}

/// The conversion state: the path to the value being converted, the errors so
/// far, the work left, and whether the models' own checks run.
#[derive(Debug)]
pub struct Context {
    path: Vec<PathSegment>,
    errors: Vec<SchemaError>,
    budget: Budget,
    model_checks: bool,
    /// The children read so far ([`Self::child`]), for the tests.
    #[cfg(test)]
    children: usize,
}

impl Default for Context {
    fn default() -> Self {
        Self::new()
    }
}

impl Context {
    /// A context at the document's root.
    pub fn new() -> Self {
        Self {
            path: Vec::new(),
            errors: Vec::new(),
            budget: Budget::new(),
            model_checks: true,
            #[cfg(test)]
            children: 0,
        }
    }

    /// A context at the document's root that runs no model's `before` check
    /// (`#[from_node(before = ...)]` on a struct), so every model's fields are
    /// converted: a check that refuses a model stops the conversion of its
    /// fields, and the faults of their shape behind it go unreported. A
    /// field's own checks still run.
    pub fn without_model_checks() -> Self {
        Self {
            model_checks: false,
            ..Self::new()
        }
    }

    /// Whether a model's `before` check runs ([`Self::without_model_checks`]).
    pub fn runs_model_checks(&self) -> bool {
        self.model_checks
    }

    /// Counts one unit of work; `false` once the budget is spent (the
    /// conversion then stops and reports [`ErrorKind::Limit`] once).
    pub fn tick(&mut self) -> bool {
        match self.budget.tick() {
            Tick::Work => true,
            Tick::Stop => false,
            Tick::StopNow => {
                self.report_limit();
                false
            }
        }
    }

    /// The one [`ErrorKind::Limit`] error of a conversion.
    fn report_limit(&mut self) {
        self.errors.push(SchemaError::new(
            ErrorKind::Limit,
            Vec::new(),
            "the document is too large to check: it expands to more than 100000 values",
        ));
    }

    /// The path to the value being converted.
    pub fn path(&self) -> &[PathSegment] {
        &self.path
    }

    /// Reports an error about `input` at the current path.
    pub fn error(&mut self, kind: ErrorKind, message: impl Into<String>, input: Node<'_>) {
        self.error_with(kind, message, input, &[]);
    }

    /// Reports an error with its `ctx` (the context `ValidationError.errors()` reports).
    pub fn error_with(
        &mut self,
        kind: ErrorKind,
        message: impl Into<String>,
        input: Node<'_>,
        context: &[(&str, String)],
    ) {
        self.error_coded(kind, message, input, context, &[]);
    }

    /// Reports an error with its `ctx` and the codes a coded
    /// before-validator found ([`SchemaError::codes`]).
    pub fn error_coded(
        &mut self,
        kind: ErrorKind,
        message: impl Into<String>,
        input: Node<'_>,
        context: &[(&str, String)],
        codes: &[&'static str],
    ) {
        if !self.tick() {
            return;
        }
        let mut error = SchemaError::new(kind, self.path.clone(), message);
        error.input = input.as_str().map(str::to_owned);
        error.context = context
            .iter()
            .map(|(key, value)| ((*key).to_owned(), value.clone()))
            .collect();
        error.codes = codes.to_vec();
        self.errors.push(error);
    }

    /// Runs `f` one step further down the path.
    pub fn at<R>(&mut self, segment: PathSegment, f: impl FnOnce(&mut Self) -> R) -> R {
        self.path.push(segment);
        let result = f(self);
        self.path.pop();
        result
    }

    /// Runs `f` under the mapping key `key`.
    pub fn at_key<R>(&mut self, key: &str, f: impl FnOnce(&mut Self) -> R) -> R {
        self.at(PathSegment::Key(key.to_owned()), f)
    }

    /// Runs `f` under the list index `index`.
    pub fn at_index<R>(&mut self, index: usize, f: impl FnOnce(&mut Self) -> R) -> R {
        self.at(PathSegment::Index(index), f)
    }

    /// Converts `node`, a child of the value being converted (a list's
    /// item, a mapping's entry, a model's field), under `segment`: one unit
    /// of work, spent before `convert` runs. `None` once the budget is spent,
    /// without running `convert`.
    ///
    /// Every conversion converts a child through here (#2625): a list's items
    /// (`Vec`), a mapping's entries (`string_map`, `objects::checks`'
    /// references, `configuration::models`' visibility columns), a model's
    /// fields (`Fields::field`, which the derive calls) and `objects::checks`'
    /// vocabulary lists. So a conversion reads at most [`BUDGET`] children:
    /// each read is a `Work` of [`Budget::tick`], which says `Work` at most
    /// [`BUDGET`] times. A union's trials, `Option` and `Box` convert the node
    /// itself; `Fields`' key scans and a model's hooks and `with` functions
    /// read the node they are given without a unit, and convert a child only
    /// through here.
    pub fn child<'n, R>(
        &mut self,
        segment: PathSegment,
        node: Node<'n>,
        convert: impl FnOnce(Node<'n>, &mut Self) -> R,
    ) -> Option<R> {
        if !self.tick() {
            return None;
        }
        #[cfg(test)]
        {
            self.children += 1;
        }
        Some(self.at(segment, |cx| convert(node, cx)))
    }

    /// How many children the conversion read ([`Self::child`]).
    #[cfg(test)]
    pub(crate) fn children(&self) -> usize {
        self.children
    }

    /// The errors reported, in order.
    pub fn into_errors(self) -> Vec<SchemaError> {
        self.errors
    }

    /// The number of errors reported so far.
    pub fn error_count(&self) -> usize {
        self.errors.len()
    }

    /// A context for a trial conversion at the current path (a union member):
    /// its errors are the caller's to keep or drop.
    fn trial(&self) -> Self {
        Self {
            path: self.path.clone(),
            errors: Vec::new(),
            budget: self.budget,
            model_checks: self.model_checks,
            #[cfg(test)]
            children: self.children,
        }
    }

    fn absorb_budget(&mut self, trial: &Self) {
        #[cfg(test)]
        {
            self.children = self.children.max(trial.children);
        }
        if self.budget.absorb(trial.budget) {
            self.report_limit();
        }
    }
}

/// A model, or a value of a model's field, built from a node.
pub trait FromNode: Sized {
    /// The value `node` holds, or `None` after reporting, in `cx`, every
    /// error that stops it.
    fn from_node(node: Node<'_>, cx: &mut Context) -> Option<Self>;

    /// The kind of value the type reads, which a union uses to tell which
    /// member a value was meant for. [`Shape::Any`] unless the type says.
    fn shape() -> Shape {
        Shape::Any
    }
}

/// A model's class name and fields, written by `#[derive(FromNode)]` on a
/// struct: what the SDK's Python classes read for `model_dump`, `repr` and the
/// serialised names (UC-1.9, #815).
pub trait Model {
    /// The class name (`#[from_node(model = "...")]`, else the Rust
    /// name).
    const CLASS: &'static str;
    /// Each field's attribute name and serialised name, in declaration order
    /// (`("schema_id", "schema")`).
    const FIELDS: &'static [(&'static str, &'static str)];
    /// Each field's Rust type as the struct writes it (`quote!`'s token
    /// text: `Option < Vec < String > >`), in the order of [`Model::FIELDS`].
    /// Reflection for the generators of a host's classes (`cargo xtask
    /// codegen`): only the `reflect` feature, which only xtask turns on,
    /// compiles it in, so no build of the engine carries these strings.
    #[cfg(feature = "reflect")]
    const FIELD_TYPES: &'static [&'static str];
    /// The struct's doc comment, as rustdoc reads it (`reflect` only).
    #[cfg(feature = "reflect")]
    const DOC: &'static str;
    /// Each field's doc comment, in the order of [`Model::FIELDS`]
    /// (`reflect` only).
    #[cfg(feature = "reflect")]
    const FIELD_DOCS: &'static [&'static str];
}

/// Converts a document's root into `T`, with every error placed (span and
/// `yaml_line`) in the document. A document with no node (empty) is `null`.
pub fn from_document<T: FromNode>(document: &Document) -> Result<T, Vec<SchemaError>> {
    let mut cx = Context::new();
    let null;
    let root: Node<'_> = match document.root_node() {
        Some(root) => root,
        None => {
            null = NodeRef::null_at(Mark::new(0, 1, 1));
            null.node()
        }
    };
    let value = T::from_node(root, &mut cx);
    let mut errors = cx.into_errors();
    if errors.is_empty()
        && let Some(value) = value
    {
        return Ok(value);
    }
    let locator = document.locator();
    for error in &mut errors {
        let field_path = error.field_path();
        error.span = locator.span(&field_path, error.kind == ErrorKind::UnknownKey);
        error.yaml_line = locator.yaml_line(&field_path);
    }
    Err(errors)
}

/// Why [`validate`] refused a document.
#[derive(Debug)]
pub enum Invalid {
    /// The structure is wrong: every error, placed.
    Structure(Vec<SchemaError>),
    /// The structure is right and garde's constraints fail. Turning each into
    /// a placed [`SchemaError`] is the work of the items that add the
    /// constraints (UC-1.3, #809, onwards).
    Constraints(garde::Report),
}

/// The conversion, then garde's constraints with `pins`.
pub fn validate<T>(document: &Document, pins: &Pins) -> Result<T, Invalid>
where
    T: FromNode + garde::Validate<Context = Pins>,
{
    let value = from_document::<T>(document).map_err(Invalid::Structure)?;
    value.validate_with(pins).map_err(Invalid::Constraints)?;
    Ok(value)
}

// ---------------------------------------------------------------------------
// Models: what the derive's expansion calls.
// ---------------------------------------------------------------------------

/// The entries of a model's mapping, or `expected_model` for anything else.
pub fn model_entries<'n>(
    node: Node<'n>,
    cx: &mut Context,
    class_name: &str,
) -> Option<Entries<'n>> {
    if !cx.tick() {
        return None;
    }
    if let Value::Map(entries) = node.value() {
        Some(entries)
    } else {
        cx.error_with(
            ErrorKind::InvalidType(ExpectedType::Model),
            messages::model_type(class_name),
            node,
            &[("class_name", class_name.to_owned())],
        );
        None
    }
}

/// What a missing key means for a field.
pub enum Missing<T> {
    /// `missing`: "missing required field".
    Required,
    /// The field's default.
    Default(fn() -> T),
}

/// A model's mapping, field by field: which entries the fields took.
pub struct Fields<'n> {
    node: Node<'n>,
    entries: Entries<'n>,
    used: Vec<bool>,
}

impl<'n> Fields<'n> {
    /// The fields of `node`, whose entries are `entries`.
    pub fn new(node: Node<'n>, entries: Entries<'n>) -> Self {
        Self {
            node,
            entries,
            used: vec![false; entries.len()],
        }
    }

    fn find(&self, name: &str) -> Option<usize> {
        self.entries
            .iter()
            .position(|entry| entry.key.as_str() == Some(name))
    }

    /// One field: the first of `names` (the serialised name, then each alias)
    /// present is converted with `convert` under that key; when none is,
    /// `missing` decides. `before` runs first on the node:
    /// `false` stops the field there.
    pub fn field<T>(
        &mut self,
        cx: &mut Context,
        names: &[&str],
        missing: Missing<T>,
        before: Option<fn(Node<'_>, &mut Context) -> bool>,
        convert: impl FnOnce(Node<'n>, &mut Context) -> Option<T>,
    ) -> Option<T> {
        let found = names
            .iter()
            .find_map(|name| self.find(name).map(|index| (index, *name)));
        let Some((index, name)) = found else {
            return match missing {
                Missing::Default(default) => Some(default()),
                Missing::Required => {
                    let key = names.first().copied().unwrap_or_default();
                    let node = self.node;
                    cx.at_key(key, |cx| {
                        cx.error(ErrorKind::Missing, messages::FIELD_REQUIRED, node);
                    });
                    None
                }
            };
        };
        self.used[index] = true;
        let value = self.entries.get(index)?.value;
        cx.child(PathSegment::Key(name.to_owned()), value, |value, cx| {
            if let Some(before) = before
                && !before(value, cx)
            {
                return None;
            }
            convert(value, cx)
        })?
    }

    /// The entries no field took, in the document's order: `invalid_mapping_key` for
    /// a key that is not a string, and, on a closed model (`closed`),
    /// `unknown_key` for every other key that `tolerated` does not name.
    pub fn finish(self, cx: &mut Context, closed: bool, tolerated: &[&str]) {
        for (entry, used) in self.entries.iter().zip(self.used) {
            if used {
                continue;
            }
            match entry.key.as_str() {
                Some(key) => {
                    if closed && !tolerated.contains(&key) {
                        cx.at_key(key, |cx| {
                            cx.error(
                                ErrorKind::UnknownKey,
                                messages::EXTRA_FORBIDDEN,
                                entry.value,
                            );
                        });
                    }
                }
                None => {
                    let key = entry.key.to_string();
                    cx.at_key(&key, |cx| {
                        cx.error(
                            ErrorKind::InvalidType(ExpectedType::MappingKey),
                            messages::INVALID_KEY,
                            entry.key,
                        );
                    });
                }
            }
        }
    }
}

/// A unit enum's value: the variant whose serialised value equals the text.
/// `literal` chooses `not_a_literal` (a `Literal[...]`) over `not_a_member` (an
/// `Enum`).
pub fn enum_value<T: Copy>(
    node: Node<'_>,
    cx: &mut Context,
    variants: &[(&str, T)],
    literal: bool,
) -> Option<T> {
    if let Some(text) = node.as_str()
        && let Some((_, value)) = variants.iter().find(|(name, _)| *name == text)
    {
        return Some(*value);
    }
    let names: Vec<&str> = variants.iter().map(|(name, _)| *name).collect();
    let expected = messages::expected(&names);
    let kind = if literal {
        ErrorKind::InvalidValue(ValueRule::NotLiteral)
    } else {
        ErrorKind::InvalidValue(ValueRule::NotMember)
    };
    cx.error_with(
        kind,
        messages::expected_value(&expected),
        node,
        &[("expected", expected.clone())],
    );
    None
}

/// A vocabulary list written as one string (`ThreatBody.impact` and
/// `.leverage`) is `vocab_list_type`, naming the field (the last key of the
/// path) and, when the string packs names with `;`, telling to split it. Use
/// it as `#[from_node(before = "opentide_schema::from_node::require_vocab_list")]`.
pub fn require_vocab_list(node: Node<'_>, cx: &mut Context) -> bool {
    let Some(text) = node.as_str() else {
        return true;
    };
    let field = cx
        .path()
        .iter()
        .rev()
        .find_map(|segment| match segment {
            PathSegment::Key(key) => Some(key.clone()),
            PathSegment::Index(_) => None,
        })
        .unwrap_or_default();
    let mut message =
        format!("must be a YAML list of {field} vocabulary names, not a single string");
    if text.contains(';') {
        message.push_str(&format!("; list each name in {text:?} as its own item"));
    }
    cx.error_with(
        ErrorKind::InvalidValue(ValueRule::VocabList),
        message,
        node,
        &[("field", field.clone()), ("value", text.to_owned())],
    );
    false
}

/// The kind of YAML value a type reads, whatever the content: what a union
/// uses to tell which member a value was meant for, and to name what it
/// accepts when no member fits.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Shape {
    /// Any value.
    Any,
    /// A string.
    String,
    /// An integer.
    Integer,
    /// A number: an integer or a float.
    Number,
    /// `true` or `false`.
    Boolean,
    /// `null`.
    Null,
    /// A list of the inner shape.
    List(Box<Shape>),
    /// A mapping (a model, or a `dict`).
    Mapping,
    /// One of several shapes (a union).
    OneOf(Vec<Shape>),
}

impl Shape {
    /// Whether `value` has this shape.
    pub fn fits(&self, value: &Value<'_>) -> bool {
        match self {
            Self::Any => true,
            Self::String => matches!(value, Value::Str(_)),
            Self::Integer => matches!(value, Value::Int(_)),
            Self::Number => matches!(value, Value::Int(_) | Value::Float(_)),
            Self::Boolean => matches!(value, Value::Bool(_)),
            Self::Null => matches!(value, Value::Null),
            Self::List(_) => matches!(value, Value::Seq(_)),
            Self::Mapping => matches!(value, Value::Map(_)),
            Self::OneOf(shapes) => shapes.iter().any(|shape| shape.fits(value)),
        }
    }

    /// The shape as a noun phrase, without an article: `string`,
    /// `list of strings`, `integers`.
    fn noun(&self, plural: bool) -> String {
        let (one, many) = match self {
            Self::Any => ("value", "values"),
            Self::String => ("string", "strings"),
            Self::Integer => ("integer", "integers"),
            Self::Number => ("number", "numbers"),
            Self::Boolean => ("boolean", "booleans"),
            Self::Null => ("null", "nulls"),
            Self::Mapping => ("mapping", "mappings"),
            Self::List(inner) => {
                let list = if plural { "lists" } else { "list" };
                return format!("{list} of {}", inner.noun(true));
            }
            Self::OneOf(shapes) => {
                let nouns: Vec<String> = shapes.iter().map(|shape| shape.noun(plural)).collect();
                return nouns.join(" or ");
            }
        };
        if plural { many } else { one }.to_owned()
    }

    /// The shapes, each with its article, as a sentence lists them:
    /// `a string, an integer or a number`. A shape named twice is named once.
    pub fn describe(shapes: &[Self]) -> String {
        let mut names: Vec<String> = Vec::new();
        for shape in shapes {
            let noun = shape.noun(false);
            let name = format!("{} {noun}", messages::article(&noun));
            if !names.contains(&name) {
                names.push(name);
            }
        }
        match names.split_last() {
            None => String::new(),
            Some((last, [])) => last.clone(),
            Some((last, rest)) => format!("{} or {last}", rest.join(", ")),
        }
    }
}

/// One member of a union: its shape and its conversion.
pub struct Member<T> {
    /// The kind of value the member reads ([`FromNode::shape`]).
    pub shape: fn() -> Shape,
    /// The conversion.
    pub convert: fn(Node<'_>, &mut Context) -> Option<T>,
}

/// A union: the first member that takes the value. When none does, the
/// errors of the member whose shape fits the value (of several, the one with
/// the fewest errors, then the first), at their own paths; when no member's
/// shape fits, one error at the value's own path, of the first member's type
/// (`expected_string`, `expected_model`, ...), naming what the union accepts.
pub fn union_value<T>(node: Node<'_>, cx: &mut Context, members: &[Member<T>]) -> Option<T> {
    let mut fitting: Option<Vec<SchemaError>> = None;
    let mut first_kind = None;
    for member in members {
        let mut trial = cx.trial();
        let value = (member.convert)(node, &mut trial);
        if trial.budget.is_stopped() && !cx.budget.is_stopped() {
            // The budget ran out in this member: the conversion stops here,
            // with this member's errors and one `Limit`, the caller's, last.
            trial.errors.retain(|error| error.kind != ErrorKind::Limit);
            cx.errors.append(&mut trial.errors);
            cx.absorb_budget(&trial);
            return None;
        }
        cx.absorb_budget(&trial);
        if trial.errors.is_empty()
            && let Some(value) = value
        {
            return Some(value);
        }
        if first_kind.is_none() {
            first_kind = trial.errors.first().map(|error| error.kind);
        }
        if (member.shape)().fits(&node.value())
            && fitting
                .as_ref()
                .is_none_or(|errors| trial.errors.len() < errors.len())
        {
            fitting = Some(trial.errors);
        }
    }
    if let Some(errors) = fitting {
        cx.errors.extend(errors);
    } else {
        let shapes: Vec<Shape> = members.iter().map(|member| (member.shape)()).collect();
        let expected = Shape::describe(&shapes);
        cx.error_with(
            first_kind.unwrap_or(ErrorKind::InvalidType(ExpectedType::Variant)),
            format!("expected {expected}"),
            node,
            &[("expected", expected.clone())],
        );
    }
    None
}

// ---------------------------------------------------------------------------
// Field types.
// ---------------------------------------------------------------------------

impl FromNode for String {
    fn from_node(node: Node<'_>, cx: &mut Context) -> Option<Self> {
        if let Value::Str(text) = node.value() {
            return Some(text.to_owned());
        }
        cx.error(
            ErrorKind::InvalidType(ExpectedType::String),
            messages::STRING_TYPE,
            node,
        );
        None
    }

    fn shape() -> Shape {
        Shape::String
    }
}

impl FromNode for i64 {
    fn from_node(node: Node<'_>, cx: &mut Context) -> Option<Self> {
        if let Value::Int(integer) = node.value() {
            return Some(integer);
        }
        cx.error(
            ErrorKind::InvalidType(ExpectedType::Integer),
            messages::INT_TYPE,
            node,
        );
        None
    }

    fn shape() -> Shape {
        Shape::Integer
    }
}

impl FromNode for f64 {
    fn from_node(node: Node<'_>, cx: &mut Context) -> Option<Self> {
        match node.value() {
            Value::Float(float) => Some(float),
            #[expect(
                clippy::cast_precision_loss,
                reason = "a number field takes an integer as the nearest float, as JSON Schema's number does"
            )]
            Value::Int(integer) => Some(integer as f64),
            _ => {
                cx.error(
                    ErrorKind::InvalidType(ExpectedType::Number),
                    messages::FLOAT_TYPE,
                    node,
                );
                None
            }
        }
    }

    fn shape() -> Shape {
        Shape::Number
    }
}

impl FromNode for bool {
    fn from_node(node: Node<'_>, cx: &mut Context) -> Option<Self> {
        if let Value::Bool(flag) = node.value() {
            return Some(flag);
        }
        cx.error(
            ErrorKind::InvalidType(ExpectedType::Bool),
            messages::BOOL_TYPE,
            node,
        );
        None
    }

    fn shape() -> Shape {
        Shape::Boolean
    }
}

impl<T: FromNode> FromNode for Option<T> {
    fn from_node(node: Node<'_>, cx: &mut Context) -> Option<Self> {
        if matches!(node.value(), Value::Null) {
            return Some(None);
        }
        T::from_node(node, cx).map(Some)
    }

    fn shape() -> Shape {
        T::shape()
    }
}

impl<T: FromNode> FromNode for Box<T> {
    fn from_node(node: Node<'_>, cx: &mut Context) -> Option<Self> {
        T::from_node(node, cx).map(Box::new)
    }

    fn shape() -> Shape {
        T::shape()
    }
}

impl<T: FromNode> FromNode for Vec<T> {
    fn from_node(node: Node<'_>, cx: &mut Context) -> Option<Self> {
        let Value::Seq(items) = node.value() else {
            cx.error(
                ErrorKind::InvalidType(ExpectedType::List),
                messages::LIST_TYPE,
                node,
            );
            return None;
        };
        let mut values = Vec::with_capacity(items.len());
        let mut ok = true;
        for (index, item) in items.iter().enumerate() {
            match cx.child(PathSegment::Index(index), item, T::from_node)? {
                Some(value) => values.push(value),
                None => ok = false,
            }
        }
        ok.then_some(values)
    }

    fn shape() -> Shape {
        Shape::List(Box::new(T::shape()))
    }
}

/// A mapping with string keys and `V` values. The ordered map keeps the
/// document's order.
fn string_map<V: FromNode, M: Default>(
    node: Node<'_>,
    cx: &mut Context,
    insert: impl Fn(&mut M, String, V),
) -> Option<M> {
    let Value::Map(entries) = node.value() else {
        cx.error(
            ErrorKind::InvalidType(ExpectedType::Mapping),
            messages::DICT_TYPE,
            node,
        );
        return None;
    };
    let mut values = M::default();
    let mut ok = true;
    for entry in entries {
        // An entry is one child: its key is read with its value.
        cx.child(
            PathSegment::Key(entry.key.to_string()),
            entry.value,
            |value, cx| {
                let name = cx.at_key("[key]", |cx| String::from_node(entry.key, cx));
                let value = V::from_node(value, cx);
                match (name, value) {
                    (Some(name), Some(value)) => {
                        insert(&mut values, name, value);
                    }
                    _ => ok = false,
                }
            },
        )?;
    }
    ok.then_some(values)
}

impl<V: FromNode> FromNode for BTreeMap<String, V> {
    fn from_node(node: Node<'_>, cx: &mut Context) -> Option<Self> {
        string_map(node, cx, |map: &mut Self, key, value| {
            map.insert(key, value);
        })
    }

    fn shape() -> Shape {
        Shape::Mapping
    }
}

impl<V: FromNode> FromNode for indexmap::IndexMap<String, V> {
    fn from_node(node: Node<'_>, cx: &mut Context) -> Option<Self> {
        string_map(node, cx, |map: &mut Self, key, value| {
            map.insert(key, value);
        })
    }

    fn shape() -> Shape {
        Shape::Mapping
    }
}

/// Any value, unchecked: a field whose structure another item checks.
impl FromNode for NodeRef {
    fn from_node(node: Node<'_>, _cx: &mut Context) -> Option<Self> {
        Some(node.to_ref())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::node::load;

    /// A union's value: the members convert to different types.
    #[derive(Debug, PartialEq)]
    enum Either {
        Texts(Vec<String>),
        Ints(Vec<i64>),
    }

    fn ints(node: Node<'_>, cx: &mut Context) -> Option<Either> {
        Vec::<i64>::from_node(node, cx).map(Either::Ints)
    }

    fn texts(node: Node<'_>, cx: &mut Context) -> Option<Either> {
        Vec::<String>::from_node(node, cx).map(Either::Texts)
    }

    /// #2625: every child a conversion reads goes through `Context::child`,
    /// so a tree of aliases far past the budget is read at most `BUDGET`
    /// times, through lists, mappings and a union's trials alike, and the
    /// conversion stops with its one `Limit`.
    #[test]
    fn a_conversion_reads_at_most_the_budget_of_children() {
        // Past the budget, yet within the loader's alias budget (#1927):
        // 21,000 written items, then five aliases of them.
        let items = vec!["x"; 21_000].join(", ");
        let text =
            format!("l0: &l0 [{items}]\nroot: {{a: *l0, b: *l0, c: *l0, d: *l0, e: [*l0]}}\n");
        let Ok(document) = load(&text) else {
            panic!("the document loads");
        };
        let root = document.root_node().unwrap().get("root").unwrap();
        let members = [
            Member {
                shape: <BTreeMap<String, Tree>>::shape,
                convert: |node, cx| <BTreeMap<String, Tree>>::from_node(node, cx).map(|_| ()),
            },
            Member {
                shape: <BTreeMap<String, Vec<String>>>::shape,
                convert: |node, cx| {
                    <BTreeMap<String, Vec<String>>>::from_node(node, cx).map(|_| ())
                },
            },
        ];
        let mut cx = Context::new();
        assert_eq!(union_value(root, &mut cx, &members), None);
        assert!(cx.children() <= BUDGET, "{}", cx.children());
        assert!(cx.budget.is_stopped());
        let errors = cx.into_errors();
        assert_eq!(
            errors
                .iter()
                .filter(|error| error.kind == ErrorKind::Limit)
                .count(),
            1
        );
    }

    /// Any value, as deep as it goes: a mapping of these, a list of them, or
    /// a string, each read by a union's trials.
    #[derive(Debug)]
    struct Tree(#[expect(dead_code, reason = "only the conversion's work is asserted")] u8);

    impl FromNode for Tree {
        fn from_node(node: Node<'_>, cx: &mut Context) -> Option<Self> {
            union_value(
                node,
                cx,
                &[
                    Member {
                        shape: <BTreeMap<String, Tree>>::shape,
                        convert: |node, cx| {
                            <BTreeMap<String, Tree>>::from_node(node, cx).map(|_| Tree(0))
                        },
                    },
                    Member {
                        shape: Vec::<Tree>::shape,
                        convert: |node, cx| Vec::<Tree>::from_node(node, cx).map(|_| Tree(0)),
                    },
                    Member {
                        shape: String::shape,
                        convert: |node, cx| String::from_node(node, cx).map(|_| Tree(0)),
                    },
                ],
            )
        }
    }

    #[test]
    fn a_union_members_work_is_the_callers() {
        let document = load("[1, 2, 3]\n").unwrap();
        let root = document.root_node().unwrap();
        let mut cx = Context::new();
        cx.budget = Budget::left(100);
        let members = [
            Member {
                shape: Vec::<String>::shape,
                convert: texts,
            },
            Member {
                shape: Vec::<i64>::shape,
                convert: ints,
            },
        ];
        assert_eq!(
            union_value(root, &mut cx, &members),
            Some(Either::Ints(vec![1, 2, 3]))
        );
        // list[str]: 3 items and 3 errors; list[int]: 3 items.
        assert_eq!(cx.budget.remaining(), 100 - 9);
        assert_eq!(cx.error_count(), 0);
    }

    #[test]
    fn a_union_that_spends_the_budget_reports_the_limit_once() {
        let document = load("[1, 2, 3, 4, 5, 6]\n").unwrap();
        let root = document.root_node().unwrap();
        let mut cx = Context::new();
        cx.budget = Budget::left(4);
        let members = [
            Member {
                shape: Vec::<String>::shape,
                convert: texts,
            },
            Member {
                shape: Vec::<i64>::shape,
                convert: ints,
            },
        ];
        assert_eq!(union_value(root, &mut cx, &members), None);
        assert_eq!(cx.budget.remaining(), 0);
        assert!(cx.budget.is_stopped());
        let errors = cx.into_errors();
        let limits = errors
            .iter()
            .filter(|error| error.kind == ErrorKind::Limit)
            .count();
        assert_eq!(limits, 1, "{errors:#?}");
        // #1614: the member that ran out keeps its errors, and the caller's
        // `Limit` comes after them.
        let kinds: Vec<ErrorKind> = errors.iter().map(|error| error.kind).collect();
        assert_eq!(
            kinds,
            [
                ErrorKind::InvalidType(ExpectedType::String),
                ErrorKind::InvalidType(ExpectedType::String),
                ErrorKind::Limit
            ],
            "{errors:#?}"
        );
    }

    #[test]
    fn error_count_is_the_errors_reported_so_far() {
        // #1614
        let document = load("x\n").unwrap();
        let root = document.root_node().unwrap();
        let mut cx = Context::new();
        assert_eq!(cx.error_count(), 0);
        cx.error(ErrorKind::Missing, "one", root);
        cx.error(ErrorKind::Missing, "two", root);
        assert_eq!(cx.error_count(), 2);
        assert_eq!(cx.into_errors().len(), 2);
    }

    fn lists() -> [Member<Either>; 2] {
        [
            Member {
                shape: Vec::<String>::shape,
                convert: texts,
            },
            Member {
                shape: Vec::<i64>::shape,
                convert: ints,
            },
        ]
    }

    fn union_errors(source: &str) -> Vec<SchemaError> {
        let document = load(source).unwrap();
        let mut cx = Context::new();
        assert_eq!(
            union_value(document.root_node().unwrap(), &mut cx, &lists()),
            None
        );
        cx.into_errors()
    }

    #[test]
    fn a_value_no_member_fits_is_one_error_at_its_own_path() {
        let errors = union_errors("{a: 1}\n");
        assert_eq!(errors.len(), 1, "{errors:#?}");
        let error = &errors[0];
        assert!(error.path.is_empty(), "{error:#?}");
        assert_eq!(error.kind, ErrorKind::InvalidType(ExpectedType::List));
        assert_eq!(
            error.message,
            "expected a list of strings or a list of integers"
        );
        assert_eq!(
            error.context.get("expected").map(String::as_str),
            Some("a list of strings or a list of integers")
        );
    }

    #[test]
    fn a_value_a_member_fits_gets_that_members_errors_at_their_paths() {
        // Both members fit a list: each has one error, so the first's is kept.
        let errors = union_errors("[1, x]\n");
        assert_eq!(errors.len(), 1, "{errors:#?}");
        assert_eq!(errors[0].path, vec![PathSegment::Index(0)]);
        assert_eq!(errors[0].kind, ErrorKind::InvalidType(ExpectedType::String));
        // The member with the fewest errors is kept.
        let errors = union_errors("[1, 2, x]\n");
        assert_eq!(errors.len(), 1, "{errors:#?}");
        assert_eq!(errors[0].path, vec![PathSegment::Index(2)]);
        assert_eq!(
            errors[0].kind,
            ErrorKind::InvalidType(ExpectedType::Integer)
        );
    }

    #[test]
    fn shapes_are_named_as_a_sentence_lists_them() {
        assert_eq!(
            Shape::describe(&[Shape::String, Shape::Integer, Shape::Number]),
            "a string, an integer or a number"
        );
        assert_eq!(
            Shape::describe(&[Shape::String, Vec::<String>::shape()]),
            "a string or a list of strings"
        );
        assert_eq!(
            Shape::describe(&[Shape::Mapping, Shape::String, Shape::Mapping]),
            "a mapping or a string"
        );
        assert!(Shape::Number.fits(&Value::Int(1)));
        assert!(!Shape::String.fits(&Value::Int(1)));
        assert!(Shape::OneOf(vec![Shape::Boolean, Shape::Mapping]).fits(&Value::Bool(true)));
        // #4220: `null` is a shape of its own, which nothing else is.
        assert!(Shape::Null.fits(&Value::Null));
        assert!(!Shape::Null.fits(&Value::Bool(false)));
        assert!(!Shape::String.fits(&Value::Null));
        assert_eq!(Shape::Null.noun(false), "null");
        assert_eq!(
            Shape::List(Box::new(Shape::Null)).noun(false),
            "list of nulls"
        );
    }
}
