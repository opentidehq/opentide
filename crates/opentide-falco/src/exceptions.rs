//! Falco rule exceptions, as Falco's rule loader reads them
//! (falcosecurity/falco `userspace/engine/rule_loader_collector.cpp`
//! `validate_exception_info`, and `rule_loader_compiler.cpp`
//! `build_rule_exception_infos`, Apache-2.0):
//!
//! - no text in `fields`, `comps` or `values` is empty, and `fields` is not an
//!   empty list;
//! - **tuple form** (`fields` a list): `comps`, absent or an empty list, is `=`
//!   for each field; else it is a list as long as `fields`, not one text, even
//!   for one field; every comparison is an operator the parser knows or a
//!   string operator with a modifier (`startswith oneof`); every row of
//!   `values` has one item per field;
//! - **single-field form** (`fields` a string): `comps`, absent or an empty
//!   list, is `in`; else it is a string, and is `in`, `pmatch`, `intersects`,
//!   or a string operator with a modifier; every value is a scalar;
//! - each field is one the source knows (a field with a transformer is
//!   compiled as `<field> exists`);
//! - then Falco writes the exception into the condition as text (`and not
//!   ((f1 c1 v1 and f2 c2 v2) or ...)`, quoting an item with a space) and
//!   compiles it with the rule: a value the field's type cannot hold, or an
//!   item the text breaks on, refuses the rule.

use crate::compile::{Compiler, Level};
use crate::loader::{TOO_LONG, collect_listed_names, expand_lists};
use crate::{Catalog, Context, expr};
use opentide_core::codes;
use vstd::prelude::*;

/// A YAML string or list of strings (`fields`, `comps`).
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, PartialEq)]
pub enum Strs {
    One(String),
    Many(Vec<String>),
}

/// One item of `values`: a scalar, or a list (a tuple row, or the list an
/// `in` item takes).
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, PartialEq)]
pub enum Item {
    Scalar(String),
    List(Vec<Item>),
}

/// One `exceptions[]` entry.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, PartialEq)]
pub struct Exception {
    pub name: String,
    pub fields: Option<Strs>,
    pub comps: Option<Strs>,
    pub values: Vec<Item>,
}

/// A finding on one exception: the key it is about (`fields`, `comps`,
/// `values`, or `name`), the code, the level, the message.
#[derive(Debug, Clone, PartialEq)]
pub struct ExceptionFinding {
    pub index: usize,
    pub key: &'static str,
    pub code: &'static str,
    pub level: Level,
    pub message: String,
}

fn is_operator(op: &str) -> bool {
    expr::OPERATORS.contains(&op)
}

/// `is_str_operator_with_modifier`.
fn is_modifier_op(op: &str) -> bool {
    let Some((base, modifier)) = op.split_once(' ') else {
        return false;
    };
    expr::MODIFIERS.contains(&modifier)
        && matches!(
            base,
            "=" | "=="
                | "!="
                | "contains"
                | "icontains"
                | "bcontains"
                | "startswith"
                | "bstartswith"
                | "endswith"
                | "glob"
                | "iglob"
                | "regex"
        )
}

fn is_list_op(op: &str) -> bool {
    expr::LIST_OPERATORS.contains(&op) || is_modifier_op(op)
}

/// Falco's `normalize_comp`.
fn normalize(op: &str) -> String {
    op.trim_matches([' ', '\t', '\r', '\n']).to_string()
}

/// Whether an entry holds an empty text, which Falco's reader refuses in each
/// of its parts ("Value must be non-empty").
// unproved(vendor): a rule of Falco's reader; the test replays its answers
fn has_empty(of: &Strs) -> bool {
    match of {
        Strs::One(text) => text.is_empty(),
        Strs::Many(texts) => texts.iter().any(String::is_empty),
    }
}

/// [`has_empty`], of a value.
// unproved(vendor): a rule of Falco's reader; the test replays its answers
fn holds_empty(item: &Item) -> bool {
    match item {
        Item::Scalar(text) => text.is_empty(),
        Item::List(items) => items.iter().any(holds_empty),
    }
}

/// A list of values inside a row, in parentheses. Falco writes nothing for a
/// list inside it, and no separator while it has written nothing.
// unproved(vendor): how Falco writes a list; the test replays its answers
fn listing(items: &[Item]) -> String {
    let mut text = String::new();
    for item in items {
        if !text.is_empty() {
            text.push_str(", ");
        }
        if let Item::Scalar(value) = item {
            text.push_str(&quote_item(value));
        }
    }
    format!("({text})")
}

fn quote_item(item: &str) -> String {
    crate::loader::quote_item(item)
}

fn paren_item(item: &str) -> String {
    if item.starts_with('(') {
        item.to_string()
    } else {
        format!("({item})")
    }
}

/// Why `source->is_valid_lhs_field` refuses a field of an exception.
enum LhsError {
    /// The source does not know the field: [`codes::FALCO_UNKNOWN_FIELD`].
    Unknown(String),
    /// A function field that does not compile, or an argument the field
    /// refuses: [`codes::FALCO_EXCEPTION`].
    Invalid(String),
}

impl LhsError {
    /// The finding's code and message.
    fn finding(self) -> (&'static str, String) {
        match self {
            Self::Unknown(message) => (codes::FALCO_UNKNOWN_FIELD, message),
            Self::Invalid(message) => (codes::FALCO_EXCEPTION, message),
        }
    }
}

/// `source->is_valid_lhs_field`.
fn valid_lhs(field: &str, source: &str) -> Result<(), LhsError> {
    let catalog = Catalog::cached();
    if field.contains('(') {
        let ast = crate::lower::parse_plain(&format!("{field} exists"))
            .map_err(|e| LhsError::Invalid(e.message))?;
        let mut compiler = Compiler::new(catalog, source);
        compiler.condition(&ast);
        return match compiler.findings.iter().find(|f| f.level == Level::Error) {
            Some(f) => Err(LhsError::Invalid(f.message.clone())),
            None => Ok(()),
        };
    }
    let (name, arg) = match field.split_once('[') {
        Some((n, a)) => match a.strip_suffix(']') {
            Some(a) => (n, Some(a)),
            None => (field, None),
        },
        None => (field, None),
    };
    crate::compile::resolve(catalog, source, name, arg)
        .map(|_| ())
        .map_err(|e| match e {
            crate::compile::FieldError::Unknown => {
                LhsError::Unknown(format!("'{field}' is not a supported filter field"))
            }
            crate::compile::FieldError::Argument(m) => LhsError::Invalid(m),
        })
}

/// Check the block's exceptions; *ctx* gives the source and the lists Falco
/// expands in the text.
// unproved(vendor): which exceptions Falco refuses, and at which part, is its
// loader's; tests replay the answers recorded from Falco
#[expect(
    clippy::too_many_lines,
    reason = "Falco's checks of one exception in its order: a refused part stops the ones after it"
)]
pub fn check(exceptions: &[Exception], ctx: &Context) -> Vec<ExceptionFinding> {
    let mut out = Vec::new();
    let field_source = ctx.field_source();
    let source = field_source.as_ref();
    let known_source = Catalog::cached().source(source).is_some();
    let mut seen = std::collections::BTreeSet::new();
    for (index, ex) in exceptions.iter().enumerate() {
        let mut push = |key: &'static str, code: &'static str, level: Level, message: String| {
            out.push(ExceptionFinding {
                index,
                key,
                code,
                level,
                message,
            });
        };
        if !seen.insert(ex.name.clone()) {
            push(
                "name",
                codes::FALCO_EXCEPTION,
                Level::Warning,
                format!(
                    "Multiple definitions of exception '{}' in the same rule",
                    ex.name
                ),
            );
        }
        let Some(fields) = &ex.fields else {
            continue;
        };
        // Read, as decode_exception_info_entry.
        let empty = [
            ("fields", has_empty(fields)),
            ("comps", ex.comps.as_ref().is_some_and(has_empty)),
            ("values", ex.values.iter().any(holds_empty)),
        ];
        if let Some((key, _)) = empty.into_iter().find(|(_, empty)| *empty) {
            push(
                key,
                codes::FALCO_EXCEPTION,
                Level::Error,
                "Value must be non-empty".into(),
            );
            continue;
        }
        if matches!(fields, Strs::Many(fs) if fs.is_empty()) {
            push(
                "fields",
                codes::FALCO_EXCEPTION,
                Level::Error,
                "Rule exception item must have fields property with a list of fields".into(),
            );
            continue;
        }
        // Validate, as validate_exception_info: an empty `comps` is an absent
        // one (`entry::is_valid`).
        let written = ex
            .comps
            .as_ref()
            .filter(|comps| !matches!(comps, Strs::Many(cs) if cs.is_empty()));
        let comps: Vec<String> = match (fields, written) {
            (Strs::Many(fs), None) => vec!["=".to_string(); fs.len()],
            (Strs::Many(fs), Some(Strs::Many(cs))) if fs.len() == cs.len() => {
                cs.iter().map(|c| normalize(c)).collect()
            }
            // One text is a list of none.
            (Strs::Many(_), Some(_)) => {
                push(
                    "comps",
                    codes::FALCO_EXCEPTION,
                    Level::Error,
                    "Fields and comps lists must have equal length".into(),
                );
                continue;
            }
            (Strs::One(_), None) => vec!["in".to_string()],
            (Strs::One(_), Some(Strs::Many(_))) => {
                push(
                    "comps",
                    codes::FALCO_EXCEPTION,
                    Level::Error,
                    "Fields and comps must both be strings".into(),
                );
                continue;
            }
            (Strs::One(_), Some(Strs::One(c))) => vec![normalize(c)],
        };
        let field_list: Vec<&str> = match fields {
            Strs::Many(fs) => fs.iter().map(String::as_str).collect(),
            Strs::One(f) => vec![f.as_str()],
        };
        let mut bad = false;
        match fields {
            Strs::Many(_) => {
                for c in &comps {
                    if !is_operator(c) && !is_modifier_op(c) {
                        push(
                            "comps",
                            codes::FALCO_EXCEPTION,
                            Level::Error,
                            format!("'{c}' is not a supported comparison operator"),
                        );
                        bad = true;
                    }
                }
            }
            Strs::One(_) => {
                let c = &comps[0];
                if !matches!(c.as_str(), "in" | "pmatch" | "intersects") && !is_modifier_op(c) {
                    // Sysdig parses no modifier, so it offers none.
                    let message = if ctx.sysdig {
                        "When fields is a single value, comps must be one of (in, pmatch, intersects)"
                    } else {
                        "When fields is a single value, comps must be one of (in, pmatch, intersects) or a modifier operator (e.g. startswith oneof)"
                    };
                    push(
                        "comps",
                        codes::FALCO_EXCEPTION,
                        Level::Error,
                        message.into(),
                    );
                    bad = true;
                }
            }
        }
        // No Sysdig validator parses an operator modifier (EU3, 2026-12-11),
        // in an exception's comps as in the condition: reported on `comps`,
        // and the exception is not compiled further.
        if ctx.sysdig {
            for c in &comps {
                if let (base, Some(modifier)) = crate::compile::split_op(c)
                    && is_modifier_op(c)
                {
                    push(
                        "comps",
                        codes::FALCO_MODIFIER_UNSUPPORTED,
                        Level::Error,
                        crate::compile::modifier_message(base, modifier),
                    );
                    bad = true;
                }
            }
        }
        if known_source {
            for f in &field_list {
                if let Err(error) = valid_lhs(f, source) {
                    let unknown = matches!(error, LhsError::Unknown(_));
                    let (code, message) = error.finding();
                    // A source Sysdig runs no field validator for deploys it
                    // all the same (`azure_platformlogs`).
                    if unknown && ctx.sysdig && crate::check::unvalidated(Catalog::cached(), source)
                    {
                        push("fields", code, Level::Warning, message);
                        continue;
                    }
                    push("fields", code, Level::Error, message);
                    bad = true;
                }
            }
        }
        if bad {
            continue;
        }
        // Build the text, as build_rule_exception_infos.
        let icond = match fields {
            Strs::One(field) => {
                let mut items = Vec::new();
                let mut scalar = true;
                for v in &ex.values {
                    match v {
                        Item::Scalar(s) => items.push(quote_item(s)),
                        Item::List(_) => scalar = false,
                    }
                }
                if !scalar {
                    push(
                        "values",
                        codes::FALCO_EXCEPTION,
                        Level::Error,
                        "Expected values array to contain a list of strings".into(),
                    );
                    continue;
                }
                if items.is_empty() {
                    continue;
                }
                format!("({field} {} ({}))", comps[0], items.join(", "))
            }
            Strs::Many(fs) => {
                let mut rows = Vec::new();
                let mut broken = false;
                for row in &ex.values {
                    let Item::List(items) = row else {
                        broken = true;
                        break;
                    };
                    if items.len() != fs.len() {
                        broken = true;
                        break;
                    }
                    let parts: Vec<String> = fs
                        .iter()
                        .zip(&comps)
                        .zip(items)
                        .map(|((f, c), item)| {
                            let value = match item {
                                Item::List(vs) => listing(vs),
                                Item::Scalar(s) if is_list_op(c) => paren_item(s),
                                Item::Scalar(s) => quote_item(s),
                            };
                            format!(" {f} {c} {value}")
                        })
                        .collect();
                    rows.push(format!("({})", parts.join(" and ")));
                }
                if broken {
                    push(
                        "values",
                        codes::FALCO_EXCEPTION,
                        Level::Error,
                        "Fields and values lists must have equal length".into(),
                    );
                    continue;
                }
                if rows.is_empty() {
                    continue;
                }
                format!("({})", rows.join(" or "))
            }
        };
        // Compile the exception's text as Falco does, inside the rule.
        let expanded = expand_lists(&icond, ctx);
        if expanded.too_long {
            push(
                "values",
                codes::FALCO_EXCEPTION,
                Level::Error,
                format!("the exception's condition is not checked: {TOO_LONG}"),
            );
            continue;
        }
        match crate::lower::parse_plain(expanded.text()) {
            Err(e) => push(
                "values",
                codes::FALCO_EXCEPTION,
                Level::Error,
                format!(
                    "the exception writes `{icond}` into the condition, which does not parse: {} (libsinsp)",
                    e.message
                ),
            ),
            Ok(ast) => {
                // Where the compiler already names a list a tenant lacks.
                let mut reported = Vec::new();
                if known_source {
                    // Compiled as the block's condition is: a Sysdig block's
                    // profile, where a source Sysdig runs no field validator
                    // for makes an unknown field a warning, and with a
                    // snapshot the tenants' lists.
                    let mut compiler = Compiler::new(Catalog::cached(), source);
                    compiler.sysdig = ctx.sysdig;
                    compiler.tenants.clone_from(&ctx.tenants);
                    compiler.condition(&ast);
                    for f in compiler.findings {
                        if f.level == Level::Error {
                            if f.code == codes::FALCO_UNKNOWN_LIST {
                                reported.push(f.span);
                            }
                            push(
                                "values",
                                codes::FALCO_EXCEPTION,
                                Level::Error,
                                format!("{} (in `{icond}`)", f.message),
                            );
                        }
                    }
                }
                // With a snapshot, a list name in parentheses some tenant
                // lacks, as in the block's condition (sysdig-1.1 1.7).
                let mut listed = Vec::new();
                if ctx.snapshotted() {
                    collect_listed_names(&ast, expanded.text(), &mut listed);
                }
                for (name, span) in listed {
                    if reported.contains(&span) || !ctx.unknown_listed(&name) {
                        continue;
                    }
                    push(
                        "values",
                        codes::FALCO_EXCEPTION,
                        Level::Error,
                        format!(
                            "`{name}` is not a list of this block nor of the snapshot of {}: it is compared as the value '{name}' (in `{icond}`)",
                            crate::tenants_shown(&ctx.lacking_list(&name))
                        ),
                    );
                }
            }
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    fn s(v: &str) -> Item {
        Item::Scalar(v.into())
    }

    fn many(v: &[&str]) -> Option<Strs> {
        Some(Strs::Many(v.iter().map(|x| x.to_string()).collect()))
    }

    fn codes_of(ex: Exception) -> Vec<(&'static str, &'static str)> {
        check(&[ex], &Context::default())
            .into_iter()
            .map(|f| (f.key, f.code))
            .collect()
    }

    #[test]
    fn tuple_and_single_forms() {
        let tuple = Exception {
            name: "e".into(),
            fields: many(&["proc.name", "proc.pname"]),
            comps: many(&["=", "in"]),
            values: vec![Item::List(vec![
                s("bash"),
                Item::List(vec![s("sshd"), s("sudo su")]),
            ])],
        };
        assert!(codes_of(tuple).is_empty());
        // A value under a list operator is a list of one (`in (sshd)`), or is one already.
        for value in ["sshd", "(sshd, sudo)"] {
            let one = Exception {
                name: "e".into(),
                fields: many(&["proc.name", "proc.pname"]),
                comps: many(&["=", "in"]),
                values: vec![Item::List(vec![s("bash"), s(value)])],
            };
            assert!(codes_of(one).is_empty(), "{value}");
        }
        let single = Exception {
            name: "e".into(),
            fields: Some(Strs::One("proc.name".into())),
            comps: None,
            values: vec![s("bash"), s("sh")],
        };
        assert!(codes_of(single).is_empty());
        let modifier = Exception {
            name: "e".into(),
            fields: Some(Strs::One("fd.name".into())),
            comps: Some(Strs::One("startswith oneof".into())),
            values: vec![s("/etc"), s("/usr")],
        };
        assert!(codes_of(modifier).is_empty());
    }

    #[test]
    fn falco_refusals() {
        let ex = |fields, comps, values| Exception {
            name: "e".into(),
            fields,
            comps,
            values,
        };
        assert_eq!(
            codes_of(ex(many(&["proc.name", "proc.pname"]), many(&["="]), vec![])),
            [("comps", codes::FALCO_EXCEPTION)]
        );
        assert_eq!(
            codes_of(ex(many(&["proc.name"]), many(&["~"]), vec![])),
            [("comps", codes::FALCO_EXCEPTION)]
        );
        assert_eq!(
            codes_of(ex(
                Some(Strs::One("proc.name".into())),
                Some(Strs::One("=".into())),
                vec![s("x")]
            )),
            [("comps", codes::FALCO_EXCEPTION)]
        );
        assert_eq!(
            codes_of(ex(
                many(&["proc.name", "proc.pid"]),
                None,
                vec![Item::List(vec![s("a")])]
            )),
            [("values", codes::FALCO_EXCEPTION)]
        );
        // A value the field's type cannot hold.
        assert_eq!(
            codes_of(ex(
                many(&["proc.pid"]),
                None,
                vec![Item::List(vec![s("abc")])]
            )),
            [("values", codes::FALCO_EXCEPTION)]
        );
        // A field the source does not know: an error, as Falco refuses it.
        assert_eq!(
            codes_of(ex(Some(Strs::One("proc.nmae".into())), None, vec![s("x")])),
            [("fields", codes::FALCO_UNKNOWN_FIELD)]
        );
        // The code follows the kind of refusal, not its wording: a name the
        // source does not know is its unknown field; a function field that
        // does not parse, or an argument the field refuses, is a refused
        // exception.
        for (field, code) in [
            ("proc.name[", codes::FALCO_UNKNOWN_FIELD),
            ("proc.name(", codes::FALCO_EXCEPTION),
            ("proc.name.nope", codes::FALCO_UNKNOWN_FIELD),
            ("proc.pid[x]", codes::FALCO_EXCEPTION),
        ] {
            assert_eq!(
                codes_of(ex(Some(Strs::One(field.into())), None, vec![s("x")])),
                [("fields", code)],
                "{field}"
            );
        }
        // A comma in an unquoted item breaks Falco's text.
        assert_eq!(
            codes_of(ex(
                Some(Strs::One("proc.name".into())),
                None,
                vec![s("a,b(")]
            )),
            [("values", codes::FALCO_EXCEPTION)]
        );
    }

    /// What Falco 0.45.2 answers (`falco -V`, 2026-12-26) for a rule with this
    /// exception (#5458).
    #[test]
    #[expect(clippy::too_many_lines, reason = "one row for each answer of Falco")]
    fn falco_reads_an_exceptions_parts_like_this() {
        let one = |text: &str| Some(Strs::One(text.into()));
        let list = |items: Vec<Item>| Item::List(items);
        let two = || many(&["proc.name", "fd.name"]);
        let name = || many(&["proc.name"]);
        let row = || vec![Item::List(vec![s("a")])];
        let rows = || vec![Item::List(vec![s("a"), s("b")])];
        let refused = |key, message| Some((key, message));
        let unequal = "Fields and comps lists must have equal length";
        let empty = "Value must be non-empty";
        let cases = [
            (
                "one text for two",
                two(),
                one("="),
                rows(),
                refused("comps", unequal),
            ),
            (
                "one text for one",
                name(),
                one("="),
                row(),
                refused("comps", unequal),
            ),
            (
                "one text, no values",
                name(),
                one("="),
                vec![],
                refused("comps", unequal),
            ),
            ("none for two", two(), many(&[]), rows(), None),
            ("none for one", name(), many(&[]), row(), None),
            (
                "none for a single field",
                one("proc.name"),
                many(&[]),
                vec![s("a")],
                None,
            ),
            (
                "a list for a single field",
                one("proc.name"),
                many(&["in"]),
                vec![s("a")],
                refused("comps", "Fields and comps must both be strings"),
            ),
            (
                "no field",
                many(&[]),
                None,
                vec![],
                refused(
                    "fields",
                    "Rule exception item must have fields property with a list of fields",
                ),
            ),
            (
                "an empty field",
                many(&[""]),
                None,
                row(),
                refused("fields", empty),
            ),
            (
                "an empty field beside one",
                many(&["proc.name", ""]),
                None,
                rows(),
                refused("fields", empty),
            ),
            (
                "an empty comparison",
                name(),
                one(""),
                row(),
                refused("comps", empty),
            ),
            (
                "an empty value",
                name(),
                None,
                vec![list(vec![s("")])],
                refused("values", empty),
            ),
            (
                "an empty single value",
                one("proc.name"),
                None,
                vec![s(""), s("a")],
                refused("values", empty),
            ),
            (
                "an empty value in a list",
                name(),
                many(&["in"]),
                vec![list(vec![list(vec![s(""), s("a")])])],
                refused("values", empty),
            ),
            (
                "a list first in a list",
                name(),
                many(&["in"]),
                vec![list(vec![list(vec![list(vec![s("x")]), s("a")])])],
                None,
            ),
            (
                "two lists first in a list",
                name(),
                many(&["in"]),
                vec![list(vec![list(vec![
                    list(vec![s("x")]),
                    list(vec![]),
                    s("a"),
                ])])],
                None,
            ),
            (
                "a list of no values",
                name(),
                many(&["in"]),
                vec![list(vec![list(vec![])])],
                None,
            ),
        ];
        for (case, fields, comps, values, expected) in cases {
            let ex = Exception {
                name: "e".into(),
                fields,
                comps,
                values,
            };
            let found = check(&[ex], &Context::default());
            let found: Vec<_> = found.iter().map(|f| (f.key, f.message.as_str())).collect();
            assert_eq!(found, Vec::from_iter(expected), "{case}");
        }
        // A list last in a list leaves a separator, and the text does not parse.
        let ex = Exception {
            name: "e".into(),
            fields: name(),
            comps: many(&["in"]),
            values: vec![list(vec![list(vec![s("a"), list(vec![s("x")])])])],
        };
        assert_eq!(codes_of(ex), [("values", codes::FALCO_EXCEPTION)]);
    }

    /// #3493 (c), sysdig-1.1 1.7: an exception's values are written into the
    /// condition, so with a snapshot their list names resolve against the
    /// block and the tenants, as the condition's do.
    #[test]
    fn with_a_snapshot_an_exceptions_lists_resolve_against_the_tenants() {
        let names = |lists: &[(&str, &[&str])]| {
            std::sync::Arc::new(opentide_core::sysdig::TenantNames {
                lists: lists
                    .iter()
                    .map(|(n, items)| {
                        (
                            (*n).to_owned(),
                            items.iter().map(|i| (*i).to_owned()).collect(),
                        )
                    })
                    .collect(),
                ..opentide_core::sysdig::TenantNames::default()
            })
        };
        let ctx =
            |tenants: Vec<(&str, std::sync::Arc<opentide_core::sysdig::TenantNames>)>| Context {
                sysdig: true,
                tenants: tenants
                    .into_iter()
                    .map(|(t, n)| (t.to_owned(), n))
                    .collect(),
                ..Context::default()
            };
        let on = |field: &str, value: &str| Exception {
            name: "e".into(),
            fields: Some(Strs::One(field.into())),
            comps: None,
            values: vec![s(value)],
        };
        let eu3 = names(&[("c2_servers", &["10.0.0.1"])]);
        let one = ctx(vec![("eu3", std::sync::Arc::clone(&eu3))]);
        // A default list the snapshot lacks, on a string field.
        let found = check(&[on("proc.name", "shell_binaries")], &one);
        assert_eq!(found.len(), 1, "{found:?}");
        assert_eq!(
            (found[0].key, found[0].code),
            ("values", codes::FALCO_EXCEPTION)
        );
        assert_eq!(found[0].level, Level::Error);
        assert!(
            found[0].message.contains("tenant `eu3`"),
            "{}",
            found[0].message
        );
        // A tenant list on a typed field is known: the compiler gets the tenants.
        assert!(check(&[on("fd.sip", "c2_servers")], &one).is_empty());
        // One a tenant lacks is named once, on a typed field too.
        let two = ctx(vec![("eu3", eu3), ("us2", names(&[]))]);
        for field in ["proc.name", "fd.sip"] {
            let found = check(&[on(field, "c2_servers")], &two);
            assert_eq!(found.len(), 1, "{field}: {found:?}");
            assert!(
                found[0].message.contains("tenant `us2`"),
                "{}",
                found[0].message
            );
        }
        // Without a snapshot, the default list expands as before.
        assert!(check(&[on("proc.name", "shell_binaries")], &ctx(Vec::new())).is_empty());
    }
}
