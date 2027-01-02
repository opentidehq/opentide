//! Calls: which stage a function is, the functions that are filters, and the
//! box of one that is not lowered.
//!
//! What is proved: no argument of a call's box stops the row, or the run, that it is asked
//! in (`signature_box`). The rest is pending (#5245).

use opentide_core::ByteSpan;
use opentide_cql::catalog::Function;
use opentide_cql::reading::{Arg, Call, Kind};
use opentide_mir::Kind as Is;
use vstd::prelude::*;

use crate::form::{Argument, Boxed, Plan, Term, Why, under};
use crate::profile::{Lowers, Signature};
use crate::words::BoxRows;

use super::calm::calm_list;
#[cfg(verus_keep_ghost)]
use super::calm::{calm, calm_argument, lemma_calm_placed, lemma_calm_worth, lemma_never_stop};
use super::filter::{Cond, RAW, number};
#[cfg(verus_keep_ghost)]
use super::flow::boxes::never_stop;
#[cfg(verus_keep_ghost)]
use super::meaning::takes_field;
#[cfg(verus_keep_ghost)]
use super::meaning::{source_at, written_number};
use super::{Columns, Flow, Lowerer};
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
#[cfg(verus_keep_ghost)]
use crate::made::plainly;
use crate::placed::plain_term;
#[cfg(verus_keep_ghost)]
use crate::told::{lemma_text_worth, worth};
#[cfg(verus_keep_ghost)]
use opentide_semantics::{env::Scope, meaning::World, value::Value};

/// What `parseUrl()` takes a URL apart into.
const URL_PARTS: [&str; 8] = [
    "scheme", "username", "password", "host", "port", "path", "fragment", "query",
];

/// Whether an argument that names a field (`as` is one) does it in backticks, which no
/// field's name has: the call is the vendor's.
pub(super) fn names_in_backticks(call: &Call) -> bool {
    let Some(function) = call.function() else {
        return false;
    };
    call.args.iter().any(|(name, value)| {
        let names = function
            .parameters
            .iter()
            .any(|p| &p.name == name && p.ty == "field");
        names && value.elements().iter().any(super::given::in_backticks)
    })
}

/// Whether a parameter of a call's function takes the name of a field.
// unproved(names): the catalogue says which do; the meaning only names it (`takes_field`)
#[verus_verify(external_body)]
#[verus_spec(r => ensures r == takes_field(call.name@, parameter@))]
pub(super) fn names_a_field(call: &Call, parameter: &str) -> bool {
    call.function().is_some_and(|f| {
        f.parameters
            .iter()
            .any(|p| p.name == parameter && p.ty == "field")
    })
}

/// How the box of a call is told one of its arguments.
#[verus_verify]
enum ToldAs {
    /// The field of a name.
    Field(String),
    /// What is written, as a value.
    Value(String),
    /// A list of fields.
    Fields(Vec<String>),
    /// A list of values.
    Values(Vec<String>),
    /// Its text.
    Source,
}

/// How an argument is told.
// unproved(library): iterators, and the catalogue; no way stops anything, so it claims nothing
#[verus_verify(external_body)]
fn told_as(call: &Call, name: &str, value: &Arg) -> ToldAs {
    let is_field = names_a_field(call, name);
    let all: Option<Vec<String>> = value.elements().iter().map(Arg::literal).collect();
    let listed = value.expr().is_none_or(|e| matches!(e.is, Kind::Array(_)));
    match all {
        None => ToldAs::Source,
        Some(mut all) if all.len() == 1 && (is_field || !listed) => {
            let one = all.remove(0);
            if is_field {
                ToldAs::Field(one)
            } else {
                ToldAs::Value(one)
            }
        }
        Some(all) if is_field => ToldAs::Fields(all),
        Some(all) => ToldAs::Values(all),
    }
}

/// The parameter and the field of it that a call reads though it does not name it: `ip` of
/// `ipLocation()`. Its answer hangs on it as on an argument.
// unproved(library): closures over the catalogue; it claims nothing
#[verus_verify(external_body)]
fn implied(call: &Call) -> Option<(String, String)> {
    let parameter = call
        .function()
        .and_then(Function::unnamed_parameter)
        .filter(|p| p.ty == "field" && call.get(&p.name).is_none())?;
    Some((parameter.name.clone(), parameter.default.clone()?))
}

/// Whether a key that the event has already keeps its value.
// unproved(library): it compares a `String` with a text, and claims nothing
#[verus_verify(external_body)]
fn keeps_keys(call: &Call) -> bool {
    call.name == "kvParse" && call.flag("override", false) != Some(true)
}

/// What a call's box is called: the box of `!f()` is not that of `f()`.
// unproved(library): `format!`; it claims nothing
#[verus_verify(external_body)]
fn box_name(call: &Call) -> String {
    let not = if call.negated { "!" } else { "" };
    format!("{not}{}", call.name)
}

#[verus_verify]
impl Lowerer<'_> {
    /// What the profile says of the box of a call.
    // unproved(library): it looks the function up in the profile, and claims nothing
    #[verus_verify(external_body)]
    fn signature_of(&self, call: &Call, why: Why) -> Option<&'static Signature> {
        match self.profile.row("function", &call.name).map(|r| &r.lowers) {
            Some(Lowers::Box(signature)) if why != Why::Unresolved => Some(signature),
            _ => None,
        }
    }

    /// An argument of a box.
    #[verus_spec(r =>
        ensures
            plainly(r.formal()),
            calm(r),
    )]
    fn told_argument(&self, of: ToldAs, cols: &Columns, at: ByteSpan) -> Term {
        match of {
            ToldAs::Field(name) => self.read(name.as_str(), cols, at).0,
            ToldAs::Value(text) => self.told_value(text.as_str(), at),
            ToldAs::Fields(names) => self.told_list(&names, true, cols, at),
            ToldAs::Values(texts) => self.told_list(&texts, false, cols, at),
            ToldAs::Source => {
                let source = Term::text(self.source(at));
                proof_decl! { let ghost text = source_at(self.query@, at); }
                let r = plain_term(&self.s, source, at);
                proof! {
                    assert forall|w: World, s: Scope| #[trigger] worth(w, r, s, Value::Str(text)) by {
                        lemma_text_worth(w, r, s, text);
                    }
                    lemma_calm_worth(r, |w: World, s: Scope| Value::Str(text));
                }
                r
            }
        }
    }

    /// What is written, as a number or a text.
    #[verus_spec(r =>
        ensures
            plainly(r.formal()),
            calm(r),
    )]
    fn told_value(&self, of: &str, at: ByteSpan) -> Term {
        let bare = number(of);
        proof_decl! { let ghost first = bare; }
        let r = plain_term(&self.s, bare, at);
        proof! {
            lemma_calm_worth(first, |w: World, s: Scope| written_number(of@));
            lemma_calm_placed(r, first);
        }
        r
    }

    /// Some fields, or some values, as one list.
    #[verus_spec(r =>
        ensures
            plainly(r.formal()),
            calm(r),
    )]
    fn told_list(&self, of: &[String], fields: bool, cols: &Columns, at: ByteSpan) -> Term {
        let mut all = Vec::new();
        let mut next = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                next <= of@.len(),
                forall|i: int| 0 <= i < all@.len() ==> calm(#[trigger] all@[i]),
            decreases of@.len() - next,
        ))]
        while next < of.len() {
            let one = if fields {
                self.read(of[next].as_str(), cols, at).0
            } else {
                self.told_value(of[next].as_str(), at)
            };
            all.push(one);
            next += 1;
        }
        let bare = calm_list(all);
        proof_decl! { let ghost first = bare; }
        let r = plain_term(&self.s, bare, at);
        proof! { lemma_calm_placed(r, first); }
        r
    }

    /// What is known of a call that is not lowered. None of its arguments stops anything,
    /// wherever it is asked.
    ///
    /// A call's box is told what a box of a form is told, the row, the call's text, the
    /// rest of the event and the elements that are looked at, and then the values of
    /// the arguments: `getField(foo)` reads the field that `foo` holds, and
    /// `lower(field=x, locale="tr")` the field `x`, so the same arguments may be
    /// answered apart from one event to the next (review (a) of #5727, R1).
    #[verus_spec(r =>
        ensures
            never_stop(self.plans(), r.args@),
    )]
    pub(super) fn signature_box(&self, call: &Call, why: Why, cols: &Columns) -> Boxed {
        let mut args = self.told(cols, call.at);
        let mut next = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                next <= call.args@.len(),
                forall|i: int| 0 <= i < args@.len() ==> calm_argument(#[trigger] args@[i]),
            decreases call.args@.len() - next,
        ))]
        while next < call.args.len() {
            let (name, value) = &call.args[next];
            let term = self.told_argument(told_as(call, name.as_str(), value), cols, value.at);
            args.push(if name.as_str() == "" {
                Argument::Of(term)
            } else {
                Argument::Named(name.clone(), term)
            });
            next += 1;
        }
        if let Some((name, field)) = implied(call) {
            let read = self.read(field.as_str(), cols, call.at).0;
            args.push(Argument::Named(name, read));
        }
        if keeps_keys(call) {
            args.push(Argument::Row);
        }
        proof! { lemma_never_stop(self.plans(), args@); }
        let name = box_name(call);
        match self.signature_of(call, why) {
            Some(signature) => signature.of(name.as_str(), args),
            None => Boxed::new(name.as_str(), why, args),
        }
    }
}

impl Lowerer<'_> {
    /// What is known of the rows a call gives, and the columns it sets.
    pub(super) fn shape(&self, call: &Call) -> (BoxRows, Option<Vec<String>>) {
        let Some(function) = call.function() else {
            return (BoxRows::Any, None);
        };
        let kind = |of: &str| function.kind.iter().any(|k| k == of);
        let under = |names: &[&str]| {
            let prefix = match call.get("as").or_else(|| call.get("field")) {
                Some(prefix) => prefix.literal()?,
                None => "ip".to_owned(),
            };
            Some(names.iter().map(|n| format!("{prefix}.{n}")).collect())
        };
        match call.name.as_str() {
            "ipLocation" => (
                BoxRows::Each,
                under(&["country", "city", "lat", "lon", "state"]),
            ),
            "asn" => (BoxRows::Each, under(&["asn", "org"])),
            // Their pages say that they give no event or one for each.
            "parseUrl" => {
                let prefix = call.literal("as");
                let prefix = prefix.or_else(|| call.literal("field"));
                let written = call.get("as").is_some() || call.get("field").is_some();
                let prefix = prefix.or_else(|| (!written).then(|| "url".to_owned()));
                let parts = prefix.map(|prefix| {
                    URL_PARTS
                        .iter()
                        .map(|part| format!("{prefix}.{part}"))
                        .collect()
                });
                (BoxRows::Some, parts)
            }
            "parseCsv" => {
                let columns = call.all("columns");
                let names = columns.iter().map(|c| c.literal()).collect();
                (BoxRows::Some, names)
            }
            "findTimestamp" | "kvParse" | "parseCEF" | "parseFixedWidth" | "parseJson"
            | "parseLEEF" | "parseTimestamp" | "parseUri" | "parseXml" => (BoxRows::Some, None),
            // The rows of the main query pass.
            "defineTable" => (BoxRows::Each, Some(Vec::new())),
            "ioc:lookup" => match call.flag("strict", false) {
                Some(false) => (BoxRows::Each, None),
                _ => (BoxRows::Some, None),
            },
            // These make rows, take columns away, or are not of the pipeline's rows.
            "copyEvent" | "split" | "join" | "match" | "matchAsArray" | "regex" | "beta:param"
            | "beta:repeating" | "drop" | "rename" | "select" | "array:drop" | "array:rename"
            | "remoteTable" | "setTimeInterval" => (BoxRows::Any, None),
            _ if function.aggregate => (BoxRows::Any, None),
            _ if kind("filter") => (BoxRows::Some, Some(Vec::new())),
            // Both write more than one field.
            "eventInternals" | "math:spherical2cartesian" => (BoxRows::Each, None),
            _ if kind("field-computation") => {
                (BoxRows::Each, call.output().map(|column| vec![column]))
            }
            _ if kind("transformation") => (BoxRows::Each, None),
            _ => (BoxRows::Any, None),
        }
    }

    /// The functions that are filters.
    pub(super) fn call_test(&mut self, call: &Call, cols: &Columns) -> Option<Cond> {
        if names_in_backticks(call) {
            return None;
        }
        let at = call.at;
        let test = match call.name.as_str() {
            "test" => Cond::of(self.test_holds(call, cols)?),
            "in" => Cond::of(self.in_values(call, cols)?),
            "wildcard" => Cond::of(self.wildcard(call, cols)?),
            "cidr" => Cond::of(self.cidr(call, cols)?),
            "text:contains" | "text:startsWith" | "text:endsWith" => {
                Cond::of(self.text_holds(call, cols)?)
            }
            "regex" => self.regex(call, cols)?,
            "array:contains" => Cond::of(self.array_contains(call, cols)?),
            "array:regex" => Cond::of(self.array_regex(call, cols)?),
            "array:exists" => Cond::of(self.array_exists(call, cols)?),
            _ => return None,
        };
        let extracts = test.extracts;
        Some(Cond {
            test: self.at(test.test, at),
            extracts,
        })
    }

    /// `createEvents()` with nothing before it makes the events itself.
    pub(super) fn create_events(&mut self, call: &Call, flow: &mut Flow, at: ByteSpan) {
        let rows: Option<Vec<Vec<Term>>> = call
            .all("rawstring")
            .iter()
            .map(|v| {
                let of = self.at(Term::text(&v.literal()?), v.at);
                Some(vec![of])
            })
            .collect();
        let first = !flow.cols.changed && flow.cols.made.is_empty();
        match rows {
            Some(rows) if first && call.only(&["rawstring"]) && self.only_source(flow) => {
                flow.plan = self.at(Plan::values(vec![RAW.to_owned()], rows), at);
            }
            _ => self.box_call(call, flow, at),
        }
    }

    /// Whether nothing was done yet to the events.
    pub(super) fn only_source(&self, flow: &Flow) -> bool {
        matches!(
            under(flow.plan.draft(), "node").map(|n| &n.kind),
            Some(Is::Str(node)) if node == "source"
        )
    }
}
