//! Falco: one exception of the rule per entry, named `opentide_<name>`, after
//! the block's own (sysdig-1.1, "Exclusions").
//!
//! Falco writes an exception into the condition as text, `and not ((f1 c1 v1
//! and f2 c2 v2) or ...)`, and then replaces every list name in that text,
//! inside quotes too. A string is a `glob` that spells each letter in both
//! cases (`[bB][uU]`): it compares without case, holds no wildcard of the
//! value's, and can never read as a list's name. `iglob` would say the same,
//! but nothing shows that a Sysdig agent has it.
//!
//! Verus: out of scope (rule 5): writes each value as Falco reads it, held by the spec's goldens and a replay

use opentide_core::codes;
use opentide_core::escape::{self, Escapes};
use opentide_core::json::{Json, Object};
use opentide_core::stitched::Stitched;
use opentide_falco::compile::{self, FieldError, Level};
use opentide_falco::exceptions::{self, Exception, Item, Strs};
use opentide_falco::{Catalog, Context};
use opentide_schema::objects::platform::Exclusion;
use opentide_schema::objects::platform::exclusion::{Condition, Literal, Operator};

use super::{Refusal, Term};

/// What the names of the exceptions opentide writes start with.
const PREFIX: &str = "opentide_";

/// The one source whose agent matches a `glob` with Windows'
/// `PathMatchSpec`, which reads `[bB]` as four characters.
const WINDOWS: &str = "windows";

/// The field whose values are the names of events.
const EVENT_TYPE: &str = "evt.type";

/// What `"…"` escapes in a Falco value.
const QUOTED: Escapes = Escapes {
    escape: '\\',
    named: &[('\\', '\\'), ('"', '"')],
};

/// What a Sysdig block's exceptions are read with.
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub(super) struct Rule {
    /// The rule's event source; `None` for a tuning of a rule that is not a
    /// Falco default rule, whose source the block does not say.
    source: Option<String>,
    /// The rule the block tunes, when the block names no source itself.
    tuned: Option<String>,
    /// The source of the tuned rule on each tenant whose snapshot has it;
    /// `None` for one opentide has no fields of.
    on_tenants: std::collections::BTreeMap<String, Option<String>>,
    /// The names of the block's own exceptions that start with [`PREFIX`].
    reserved: Vec<String>,
    /// The block's lists, by name.
    lists: std::collections::BTreeMap<String, Vec<String>>,
}

impl Rule {
    pub(super) fn of(block: Option<&Json>) -> Self {
        let text = |key: &str| {
            block
                .and_then(|block| block.get(key)?.as_str())
                .filter(|text| !text.trim().is_empty())
        };
        let items = |holder: Option<&Json>, key: &str| match holder.and_then(|it| it.get(key)) {
            Some(Json::Array(items)) => items.clone(),
            _ => Vec::new(),
        };
        let name = |item: &Json| item.get("name").map(Json::to_text);
        let (source, tuned) = match (text("source"), text("append_to_rule")) {
            (Some(source), _) => (Some(source.to_owned()), None),
            (None, Some(tuned)) => {
                let default = Catalog::cached().rules.get(tuned);
                (default.map(|rule| rule.source.clone()), Some(tuned))
            }
            (None, None) => (Some(opentide_falco::DEFAULT_SOURCE.to_owned()), None),
        };
        Self {
            source,
            tuned: tuned.map(str::to_owned),
            on_tenants: std::collections::BTreeMap::new(),
            reserved: items(block, "exceptions")
                .iter()
                .filter_map(name)
                .filter(|name| name.starts_with(PREFIX))
                .collect(),
            lists: items(block, "lists")
                .iter()
                .filter_map(|list| {
                    let values = items(Some(list), "items");
                    Some((name(list)?, values.iter().map(Json::to_text).collect()))
                })
                .collect(),
        }
    }

    /// Keeps, of `sources`, the tuned rule's on each tenant. One opentide has
    /// no field list of (`observation`, or a source newer than it) says too
    /// little to compile by, so the rule's source is not known there.
    pub(super) fn learn(&mut self, sources: &opentide_core::sysdig::RuleSources) {
        let Some(tuned) = &self.tuned else {
            return;
        };
        self.on_tenants = sources
            .iter()
            .filter_map(|(tenant, rules)| Some((tenant, rules.get(tuned)?)))
            .map(|(tenant, source)| (tenant.clone(), has_fields(source).then(|| source.clone())))
            .collect();
    }

    /// The rule's source on `tenant`: its snapshot's, else the block's. For
    /// no tenant (`""`), one that some tenant's snapshot gives, not `windows`
    /// where they differ: each tenant's own compile holds it to its source.
    pub(super) fn source_on(&self, tenant: &str) -> Option<&str> {
        let any = || {
            let sources = self.on_tenants.values().flatten();
            sources.min_by_key(|source| *source == WINDOWS)
        };
        let source = match self.on_tenants.get(tenant) {
            Some(source) => source.as_ref(),
            None if tenant.is_empty() => any().or(self.source.as_ref()),
            None => self.source.as_ref(),
        };
        source.map(String::as_str)
    }

    /// The rule as `tenant` has it, when its snapshot gives another source
    /// than the block does.
    pub(super) fn on(&self, tenant: &str) -> Option<Self> {
        let source = self.source_on(tenant);
        (source != self.source.as_deref()).then(|| Self {
            source: source.map(str::to_owned),
            ..self.clone()
        })
    }

    /// The first of the block's own exceptions named as opentide names the
    /// ones it writes, as the sentence of `exclusion_duplicate`.
    pub(super) fn reserved(&self) -> Option<String> {
        self.reserved.first().map(|name| {
            format!(
                "the block's exception {name:?} starts with `{PREFIX}`, which names the \
                 exceptions opentide writes for exclusions: rename it"
            )
        })
    }

    fn context(&self, source: &str) -> Context {
        Context {
            source: Some(source.to_owned()),
            lists: self.lists.clone(),
            append: Some(false),
            sysdig: true,
            ..Context::default()
        }
    }

    /// The type of `field`, whether it is a list, and the source it is one
    /// of: the rule's, or, where that is not known, the first that has it.
    fn typed(&self, field: &str) -> Result<Field, Refusal> {
        let catalog = Catalog::cached();
        let (name, argument) = match field.split_once('[') {
            Some((name, argument)) => (name, argument.strip_suffix(']')),
            None => (field, None),
        };
        let find = |source: &str| {
            let key = self.context(source).field_source().into_owned();
            compile::resolve(catalog, &key, name, argument).map(|found| Field {
                ty: found.ty,
                list: found.list,
                source: source.to_owned(),
            })
        };
        let unknown = |of: &str| Refusal {
            code: codes::EXCLUSION_FIELD,
            why: format!("`{field}`, which is not a field of {of}"),
        };
        let Some(source) = &self.source else {
            return opentide_core::sysdig::SOURCES
                .iter()
                .find_map(|source| find(source.name).ok())
                .ok_or_else(|| unknown("any Sysdig event source"));
        };
        match find(source) {
            Ok(found) => Ok(found),
            Err(FieldError::Argument(why)) => Err(Refusal {
                code: codes::EXCLUSION_FIELD,
                why: format!("`{field}`: {why}"),
            }),
            // Sysdig checks no field name of such a source, so the catalogue
            // may lack one: the plugins' fields are texts.
            Err(FieldError::Unknown) if unvalidated(source) => Ok(Field {
                ty: "CHARBUF".to_owned(),
                list: false,
                source: source.clone(),
            }),
            Err(FieldError::Unknown) => Err(unknown(&format!("the event source `{source}`"))),
        }
    }

    /// Why a `glob` that spells letters in both cases cannot be sent, when
    /// it cannot.
    fn no_glob(&self) -> Option<&'static str> {
        match self.source.as_deref() {
            Some(WINDOWS) => Some(
                "on a windows rule: the Windows agent has no comparison shown to ignore case \
                 there; `contains` compiles",
            ),
            None => Some(
                "on a tuning of a rule whose event source opentide does not know, and a windows \
                 one cannot take it: `contains` compiles, and `opentide sync sysdig` writes the \
                 tenant's rules, which give the source",
            ),
            Some(_) => None,
        }
    }

    /// One condition: its comparison and a value for each row.
    fn compared(&self, condition: &Condition) -> Result<(Compared, String), Refusal> {
        let field = condition.field.as_str();
        let typed = self.typed(field)?;
        if field == EVENT_TYPE && typed.source == opentide_falco::DEFAULT_SOURCE {
            return Ok((event_type(&condition.operator)?, typed.source));
        }
        let compared = match &condition.operator {
            Operator::Cidr(ranges) if NETWORKS.contains(&typed.ty.as_str()) => Compared {
                comp: "=",
                values: ranges.clone(),
            },
            Operator::Cidr(_) => {
                return Err(Refusal::operator(format!(
                    "`cidr` on `{field}`, which is not a network field{}",
                    network_of(field)
                        .map_or_else(String::new, |other| format!(": write `{other}`"))
                )));
            }
            Operator::Is(values) => self.is(field, &typed, values)?,
            Operator::Contains(text) => self.text(field, &typed, "contains", text)?,
            Operator::StartsWith(text) => self.text(field, &typed, "starts_with", text)?,
            Operator::EndsWith(text) => self.text(field, &typed, "ends_with", text)?,
        };
        compile::comparable(compared.comp, &typed.ty, typed.list).map_err(|_| {
            let kind = if typed.list { "a list" } else { "no text" };
            Refusal::operator(format!(
                "a comparison without case on `{field}`, which is {kind}"
            ))
        })?;
        for value in &compared.values {
            if let Some(list) = self.list_in(value) {
                return Err(Refusal::operator(format!(
                    "{value} on `{field}`: Falco would replace the list name `{list}` in it"
                )));
            }
        }
        Ok((compared, typed.source))
    }

    /// The list, of the block's and Falco's defaults, whose name Falco would
    /// replace in `value`.
    fn list_in(&self, value: &str) -> Option<String> {
        self.lists
            .keys()
            .chain(Catalog::cached().lists.keys())
            .find(|name| opentide_falco::occurs_delimited(value, name))
            .cloned()
    }

    fn is(&self, field: &str, typed: &Field, values: &[Literal]) -> Result<Compared, Refusal> {
        let ty = typed.ty.as_str();
        let exact = |written: Vec<String>| Compared {
            comp: "=",
            values: written,
        };
        if NETWORKS.contains(&ty) {
            return Err(Refusal::operator(format!(
                "`is` on `{field}`, which is a network: write `cidr`"
            )));
        }
        if ADDRESSES.contains(&ty) {
            let address = |value: &Literal| match value {
                Literal::Str(text) if mapped(text).is_some() => Err(Refusal::operator(format!(
                    "{text:?} on `{field}`, an IPv4 address written as IPv6, which Falco does \
                         not read: write `{}`",
                    mapped(text).unwrap_or(std::net::Ipv4Addr::UNSPECIFIED)
                ))),
                Literal::Str(text) if text.parse::<std::net::IpAddr>().is_ok() => Ok(text.clone()),
                other => Err(Refusal::operator(format!(
                    "{} on `{field}`, which is an IP address",
                    shown(other)
                ))),
            };
            return Ok(exact(values.iter().map(address).collect::<Result<_, _>>()?));
        }
        if ty == "BOOL" {
            let boolean = |value: &Literal| match value {
                Literal::Bool(flag) => Ok(flag.to_string()),
                other => Err(Refusal::operator(format!(
                    "{} on `{field}`, which is `true` or `false`",
                    shown(other)
                ))),
            };
            return Ok(exact(values.iter().map(boolean).collect::<Result<_, _>>()?));
        }
        if !TEXTS.contains(&ty) {
            let numbers = values.iter().map(|value| number(field, ty, value));
            return Ok(exact(numbers.collect::<Result<_, _>>()?));
        }
        // The file's `1.10` reads as 1.1: a version tag would match another.
        if let Some(float) = values
            .iter()
            .find(|value| matches!(value, Literal::Float(_)))
        {
            return Err(Refusal::operator(format!(
                "the number {} on `{field}`, which is a text: write it in quotes, as the event \
                 has it",
                super::scalar(float)
            )));
        }
        let texts: Vec<String> = values.iter().map(super::scalar).collect();
        if texts.iter().all(|text| !has_case(text)) {
            return Ok(exact(texts.iter().map(|text| quoted(text)).collect()));
        }
        Ok(Compared {
            comp: "glob",
            values: texts
                .iter()
                .map(|text| self.glob("is", text, "", ""))
                .collect::<Result<_, _>>()?,
        })
    }

    fn text(
        &self,
        field: &str,
        typed: &Field,
        operator: &str,
        text: &str,
    ) -> Result<Compared, Refusal> {
        if !TEXTS.contains(&typed.ty.as_str()) {
            return Err(Refusal::operator(format!(
                "`{operator}` on `{field}`, which is not a text"
            )));
        }
        let (before, after) = match operator {
            "contains" if self.no_glob().is_some() => {
                only_ascii_case(text)?;
                return Ok(Compared {
                    comp: "icontains",
                    // Capitals: a list Falco knows and opentide does not would be replaced
                    // where a word of the text is its name.
                    values: vec![quoted(&text.to_ascii_uppercase())],
                });
            }
            "contains" => ("*", "*"),
            "starts_with" => ("", "*"),
            _ => ("*", ""),
        };
        Ok(Compared {
            comp: "glob",
            values: vec![self.glob(operator, text, before, after)?],
        })
    }

    /// `text` as a `glob` that ignores its case.
    fn glob(
        &self,
        operator: &str,
        text: &str,
        before: &str,
        after: &str,
    ) -> Result<String, Refusal> {
        if let Some(why) = self.no_glob() {
            return Err(Refusal::operator(format!("`{operator}` {why}")));
        }
        only_ascii_case(text)?;
        let mut pattern = before.to_owned();
        for c in text.chars() {
            match c {
                '\\' => pattern.push_str("\\\\"),
                '*' | '?' | '[' => pattern.extend(['[', c, ']']),
                _ if c.is_ascii_alphabetic() => {
                    pattern.extend(['[', c.to_ascii_lowercase(), c.to_ascii_uppercase(), ']']);
                }
                _ => pattern.push(c),
            }
        }
        pattern.push_str(after);
        Ok(value(&pattern))
    }

    /// `entry` as one exception: a row for each combination of the values.
    /// The error names the condition that cannot be written.
    pub(super) fn exception(&self, entry: &Exclusion) -> Result<Json, (usize, Refusal)> {
        let mut fields = Vec::new();
        let mut comps = Vec::new();
        let mut rows: Vec<Vec<String>> = vec![Vec::new()];
        for (at, condition) in entry.r#match.iter().flatten().enumerate() {
            let (compared, source) = self.compared(condition).map_err(|why| (at, why))?;
            let alone = [Exception {
                name: String::new(),
                fields: Some(Strs::Many(vec![condition.field.clone()])),
                comps: Some(Strs::Many(vec![compared.comp.to_owned()])),
                values: compared
                    .values
                    .iter()
                    .map(|value| Item::List(vec![Item::Scalar(value.clone())]))
                    .collect(),
            }];
            // Falco's own reading of it, the last word on a value.
            if let Some(refused) = exceptions::check(&alone, &self.context(&source))
                .into_iter()
                .find(|finding| finding.level == Level::Error)
            {
                return Err((
                    at,
                    Refusal {
                        code: codes::EXCLUSION_QUERY,
                        why: format!("`{}`: {}", condition.field, refused.message),
                    },
                ));
            }
            fields.push(condition.field.clone());
            comps.push(compared.comp.to_owned());
            rows = rows
                .iter()
                .flat_map(|row| {
                    compared.values.iter().map(move |value| {
                        let mut row = row.clone();
                        row.push(value.clone());
                        row
                    })
                })
                .collect();
        }
        let texts = |items: Vec<String>| Json::Array(items.into_iter().map(Json::Str).collect());
        let mut out = Object::new();
        let name = format!("{PREFIX}{}", entry.name.replace('-', "_"));
        out.insert("name".into(), Json::Str(name));
        out.insert("fields".into(), texts(fields));
        out.insert("comps".into(), texts(comps));
        out.insert(
            "values".into(),
            Json::Array(rows.into_iter().map(texts).collect()),
        );
        Ok(Json::Object(out))
    }
}

/// A field as the catalogue has it.
struct Field {
    ty: String,
    list: bool,
    source: String,
}

/// A condition's comparison, and each value as the exception holds it.
struct Compared {
    comp: &'static str,
    values: Vec<String>,
}

const NETWORKS: [&str; 3] = ["IPNET", "IPV4NET", "IPV6NET"];
const ADDRESSES: [&str; 3] = ["IPADDR", "IPV4ADDR", "IPV6ADDR"];
const TEXTS: [&str; 3] = ["CHARBUF", "FSPATH", "FSRELPATH"];

/// Whether the catalogue holds the fields of `source` on Sysdig.
fn has_fields(source: &str) -> bool {
    let context = Context {
        source: Some(source.to_owned()),
        sysdig: true,
        ..Context::default()
    };
    Catalog::cached()
        .sysdig
        .contains_key(context.field_source().as_ref())
}

/// Whether Sysdig checks no field name of `source`.
fn unvalidated(source: &str) -> bool {
    Catalog::cached()
        .sysdig
        .get(source)
        .is_some_and(|fields| fields.validates == opentide_falco::Validates::Nothing)
}

/// The network field beside an address field: `fd.snet` for `fd.sip`.
fn network_of(field: &str) -> Option<String> {
    let side = field.strip_prefix("fd.")?.strip_suffix("ip")?;
    matches!(side, "" | "c" | "s" | "l" | "r").then(|| format!("fd.{side}net"))
}

/// The numbers a field of type `ty` can hold. Falco keeps only the bits that
/// fit, so `fd.sport = 65979` would match port 443.
fn bounds(ty: &str) -> Option<(i64, i64)> {
    Some(match ty {
        "INT8" => (i64::from(i8::MIN), i64::from(i8::MAX)),
        "INT16" => (i64::from(i16::MIN), i64::from(i16::MAX)),
        "INT32" | "PID32" => (i64::from(i32::MIN), i64::from(i32::MAX)),
        "UINT8" | "FLAGS8" | "ENUMFLAGS8" | "SIGTYPE" => (0, i64::from(u8::MAX)),
        "UINT16" | "FLAGS16" | "ENUMFLAGS16" | "PORT" | "SYSCALLID" => (0, i64::from(u16::MAX)),
        "UINT32" | "UID" | "GID" | "FLAGS32" | "ENUMFLAGS32" | "MODE" => (0, i64::from(u32::MAX)),
        "UINT64" | "RELTIME" | "ABSTIME" => (0, i64::MAX),
        "INT64" | "PID" | "FD" | "ERRNO" => (i64::MIN, i64::MAX),
        _ => return None,
    })
}

/// A value of a number field.
fn number(field: &str, ty: &str, value: &Literal) -> Result<String, Refusal> {
    let refused = |what: String| {
        Err(Refusal::operator(format!(
            "{} on `{field}`, which is {what}",
            shown(value)
        )))
    };
    match value {
        Literal::Int(number) => {
            let Some((low, high)) = bounds(ty) else {
                return refused("no text and no number".to_owned());
            };
            if (low..=high).contains(number) {
                Ok(number.to_string())
            } else {
                refused(format!("a number from {low} to {high}"))
            }
        }
        _ if bounds(ty).is_none() => refused("no text and no number".to_owned()),
        _ => refused("a whole number".to_owned()),
    }
}

/// A value as a message names it: a string in quotes.
fn shown(value: &Literal) -> String {
    match value {
        Literal::Str(text) => format!("{text:?}"),
        other => super::scalar(other),
    }
}

/// The IPv4 address `text` writes as IPv6 (`::ffff:10.0.0.1`).
fn mapped(text: &str) -> Option<std::net::Ipv4Addr> {
    text.parse::<std::net::Ipv6Addr>().ok()?.to_ipv4_mapped()
}

/// `evt.type`, whose every value Falco looks up in its table of events,
/// whatever the operator: a pattern is an event it does not know, and the
/// rule does not load.
fn event_type(operator: &Operator) -> Result<Compared, Refusal> {
    let refused = |what: String| Err(Refusal::operator(format!("{what} on `{EVENT_TYPE}`")));
    let Operator::Is(values) = operator else {
        return refused("a part of an event's name, which Falco does not take: write `is`,".into());
    };
    let catalog = Catalog::cached();
    let mut names = Vec::new();
    for value in values {
        let name = super::scalar(value).to_ascii_lowercase();
        if catalog.event(&name).is_none() && !catalog.syscalls.contains(&name) {
            return refused(format!("{}, which is no event Falco knows,", shown(value)));
        }
        names.push(name);
    }
    Ok(Compared {
        comp: "=",
        values: names,
    })
}

fn has_case(text: &str) -> bool {
    text.chars().any(|c| c.to_lowercase().ne(c.to_uppercase()))
}

/// Falco ignores the case of ASCII letters only.
fn only_ascii_case(text: &str) -> Result<(), Refusal> {
    match text
        .chars()
        .find(|c| !c.is_ascii() && c.to_lowercase().ne(c.to_uppercase()))
    {
        Some(letter) => Err(Refusal::operator(format!(
            "`{letter}` in {text:?}: Falco ignores the case of a to z only"
        ))),
        None => Ok(()),
    }
}

/// `text` in quotes, which are no delimiter: a text that is one word can
/// never read as a list's name.
fn quoted(text: &str) -> String {
    format!("\"{}\"", escape::write(&QUOTED, text))
}

/// `text` as an exception's value: as it is where Falco's bare text can hold
/// it, else in quotes, which Falco's loader keeps.
fn value(text: &str) -> String {
    let bare = !text.starts_with('-')
        && text.chars().all(|c| {
            c.is_ascii_alphanumeric()
                || matches!(c, '_' | '-' | '.' | '/' | ':' | '*' | '[' | ']' | '\\')
        });
    if bare { text.to_owned() } else { quoted(text) }
}

/// The exceptions, as a JSON list: the compile adds them to the block's own.
pub(super) fn assemble<'q>(base: &'q str, terms: &[Term<'_>]) -> Stitched<'q> {
    let mut list = Stitched::around(base).glue("[");
    let exceptions = terms
        .iter()
        .enumerate()
        .filter_map(|(at, term)| match term {
            Term::Clause(exception) => Some((at, exception.to_compact())),
            Term::Matched(_) | Term::Stage(_) | Term::Raw(_) => None,
        });
    for (nth, (at, exception)) in exceptions.enumerate() {
        if nth > 0 {
            list = list.glue(",");
        }
        list = list.entry(at, &exception);
    }
    list.glue("]")
}
