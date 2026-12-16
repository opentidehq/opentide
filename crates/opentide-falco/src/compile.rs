//! What libsinsp's filter compiler (`filter.cpp`, `sinsp_filtercheck*.cpp`,
//! `filter_compare.cpp`, `value_parser.cpp`, the transformers) checks once a
//! condition parses, over [`crate::expr::Expr`]:
//!
//! - **field resolution**, class by class in libsinsp's order: a name is
//!   resolved by the first class that knows a prefix of it, and only when that
//!   prefix is the whole name; the argument rules of each field (`proc.aname[N]`
//!   takes an index, `proc.env[KEY]` a key, `evt.arg.NAME` an event argument,
//!   `evt.type.is.NAME` an event, plugin fields their `Index` / `Key` /
//!   `Required` flags);
//! - **operator and type**: `flt_is_comparable` over the transformed type and
//!   list-ness of the left side, including modifiers on IP fields;
//! - **values**: parsed as the field's type (`string_to_rawval`): integers for
//!   numeric fields, `true` / `false`, IPv4 and IPv6 addresses and networks,
//!   ports, hex strings for `bcontains` and `bstartswith`, regex patterns;
//!   `evt.type` values against the event table and syscall names;
//! - **transformers**: the types each accepts (`tolower` on strings, `len` on
//!   strings, buffers and lists, `b64` on strings and buffers), fields that
//!   refuse transformers, `join` / `concat` / `getopt` arity and argument types,
//!   field arguments on transformers;
//! - **right-hand side fields** (`val(...)`, a transformer): not with `pmatch`
//!   or `regex`, not on networks, not on `EPF_NO_RHS` fields, and the same type
//!   on both sides;
//! - libsinsp's **compile warnings**: a regex a plain operator could replace, a
//!   value that is a field name or a transformer call;
//! - Falco's rule-loader warnings: deprecated fields, `<NA>` checks on
//!   `ka.` / `jevt.` fields.
//!
//! A field the catalogue does not know is a warning, not an error: plugins and
//! the Sysdig agent add fields.

use crate::catalog::{ArgRule, Catalog, Field};
use crate::expr::{Expr, Span, TRANSFORMERS};
use opentide_core::codes;
use std::collections::HashMap;
use std::net::{Ipv4Addr, Ipv6Addr};
use std::sync::OnceLock;

/// How bad a finding is.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Level {
    Error,
    Warning,
}

/// One finding, with the span of the condition it is about.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Finding {
    pub code: &'static str,
    pub level: Level,
    pub message: String,
    pub span: Span,
    pub suggestion: Option<String>,
}

/// A field resolved for a source: the catalogue row and the type it extracts.
#[derive(Debug, Clone)]
pub struct Resolved<'c> {
    pub field: &'c Field,
    pub ty: String,
    pub list: bool,
}

/// Why a field does not resolve.
#[derive(Debug, Clone)]
pub enum FieldError {
    /// No class knows the name: libsinsp's "nonexistent field".
    Unknown,
    /// A known field, with an argument it refuses or a missing one.
    Argument(String),
}

/// The value type a check extracts: a libsinsp type name and list-ness.
#[derive(Debug, Clone, PartialEq, Eq)]
struct Ty {
    name: String,
    list: bool,
}

impl Ty {
    fn new(name: &str, list: bool) -> Ty {
        Ty {
            name: name.to_string(),
            list,
        }
    }
}

/// A compiled extraction: what libsinsp's `get_field_info` (`original`) and
/// `get_transformed_field_info` (`ty`) would return, with the flags that
/// matter to comparisons.
#[derive(Debug, Clone)]
struct Check {
    /// What the argument check of a multivalue transformer reads (`get_field_info`).
    original: Ty,
    /// After transformers (`get_transformed_field_info`).
    ty: Ty,
    no_rhs: bool,
    no_transformer: bool,
    /// The field, when the check is one (not a literal or a multivalue transformer).
    field: Option<String>,
    /// A plain field name, with no argument: `evt.type`, for the event check.
    plain: Option<String>,
}

const NUMERIC: &[&str] = &[
    "INT8",
    "INT16",
    "INT32",
    "INT64",
    "UINT8",
    "UINT16",
    "UINT32",
    "UINT64",
    "ERRNO",
    "FD",
    "PID",
    "SYSCALLID",
    "SIGTYPE",
    "RELTIME",
    "ABSTIME",
    "PORT",
    "FLAGS8",
    "FLAGS16",
    "FLAGS32",
    "DOUBLE",
    "MODE",
    "ENUMFLAGS8",
    "ENUMFLAGS16",
    "ENUMFLAGS32",
];
const IP_TYPES: &[&str] = &[
    "IPV4ADDR", "IPV4NET", "IPV6ADDR", "IPV6NET", "IPADDR", "IPNET",
];
const NET_TYPES: &[&str] = &["IPNET", "IPV4NET", "IPV6NET"];
const STRING_TYPES: &[&str] = &["CHARBUF", "FSPATH", "FSRELPATH"];
const LIST_TYPES: &[&str] = &[
    "CHARBUF", "UINT64", "RELTIME", "ABSTIME", "BOOL", "IPADDR", "IPNET",
];

/// Why Sysdig refuses `base modifier (...)`, and what to write instead: none
/// of Sysdig's validators (the Linux agent's libsinsp, falcocloud) parses an
/// operator modifier (EU3, 2026-12-11: `unexpected token after 'anyof'`).
pub(crate) fn modifier_message(base: &str, modifier: &str) -> String {
    // `oneof` is exactly one value matching, so only the forms that are
    // `in` for distinct values rewrite directly; `!= anyof` is nearly always
    // true as written, and `!= allof` is `not ... in`.
    let instead = match (base, modifier) {
        ("=" | "==", "anyof" | "oneof") | ("!=", "oneof") => {
            "write `in (...)` (for distinct values)".to_string()
        }
        ("!=", "allof") => "write `not field in (...)`".to_string(),
        ("!=", _) => "as written it means `(field != a or field != b)`, which is nearly always true: you likely mean `not field in (...)`".to_string(),
        (_, "allof") => format!("expand it as `(field {base} a and field {base} b)`"),
        (_, "oneof") => format!(
            "there is no direct rewrite, as `oneof` means exactly one value matches: expand it with `and` and `not` (`(field {base} a and not field {base} b) or (not field {base} a and field {base} b)`) or split the rule"
        ),
        _ => format!("expand it as `(field {base} a or field {base} b)`"),
    };
    format!(
        "Sysdig does not parse the `{modifier}` operator modifier and refuses the rule: {instead}"
    )
}

/// `(op, modifier)` from a parsed operator (`= anyof`, `contains`).
pub(crate) fn split_op(op: &str) -> (&str, Option<&str>) {
    match op.split_once(' ') {
        Some((o, m)) => (o, Some(m)),
        None => (op, None),
    }
}

/// libsinsp's `flt_is_comparable`, with its messages.
pub fn comparable(op: &str, ty: &str, list: bool) -> Result<(), String> {
    let (base, modifier) = split_op(op);
    let base = if base == "==" { "=" } else { base };
    if base == "exists" {
        return Ok(());
    }
    let refuse = |what: &str| Err(format!("'{op}' operator not supported for {what}"));
    if list {
        if !LIST_TYPES.contains(&ty) {
            return Err(format!("list filters are not supported for type '{ty}'"));
        }
        return if matches!(base, "in" | "intersects") {
            Ok(())
        } else {
            Err(format!("'{op}' operator not supported list filters"))
        };
    }
    if NUMERIC.contains(&ty) {
        return if matches!(
            base,
            "=" | "!=" | "<" | "<=" | ">" | ">=" | "in" | "intersects"
        ) {
            Ok(())
        } else {
            refuse("numeric filters")
        };
    }
    if ty == "BOOL" {
        return if matches!(base, "=" | "!=" | "in" | "intersects") {
            Ok(())
        } else {
            refuse("numeric filters")
        };
    }
    if IP_TYPES.contains(&ty) {
        let ok = matches!(base, "=" | "!=" | "in" | "intersects");
        if modifier.is_some() && !ok {
            return Err(format!(
                "'{op}' with modifier not supported for ip address and network filters"
            ));
        }
        return if ok {
            Ok(())
        } else {
            refuse("ip address and network filters")
        };
    }
    if STRING_TYPES.contains(&ty) {
        return if matches!(
            base,
            "=" | "!="
                | "<"
                | "<="
                | ">"
                | ">="
                | "contains"
                | "in"
                | "icontains"
                | "startswith"
                | "glob"
                | "pmatch"
                | "endswith"
                | "intersects"
                | "iglob"
                | "regex"
        ) {
            Ok(())
        } else {
            refuse("string filters")
        };
    }
    if ty == "BYTEBUF" {
        return if matches!(
            base,
            "=" | "!="
                | "contains"
                | "in"
                | "startswith"
                | "endswith"
                | "intersects"
                | "bcontains"
                | "bstartswith"
        ) {
            Ok(())
        } else {
            refuse("buffer filters")
        };
    }
    Err(format!("'{op}' operator not supported for type '{ty}'"))
}

/// sscanf `"%d%c" == 1` (or `%u`): optional leading whitespace, a sign, digits,
/// nothing after.
fn scanf_int(s: &str) -> bool {
    let t = s.trim_start_matches([' ', '\t', '\n', '\r', '\u{b}', '\u{c}']);
    let digits = t.strip_prefix(['+', '-']).unwrap_or(t);
    !digits.is_empty() && digits.bytes().all(|b| b.is_ascii_digit())
}

/// Service names libsinsp resolves with `getservbyname` on most hosts.
const SERVICES: &[&str] = &[
    "ftp",
    "ssh",
    "telnet",
    "smtp",
    "domain",
    "http",
    "https",
    "pop3",
    "imap",
    "ldap",
    "ldaps",
    "ntp",
    "snmp",
    "mysql",
    "postgresql",
    "redis",
    "kerberos",
    "rsync",
    "nfs",
    "smb",
    "microsoft-ds",
    "netbios-ssn",
    "sunrpc",
    "bgp",
    "irc",
    "imaps",
    "pop3s",
    "submission",
];

/// What `string_to_rawval` refuses for *ty*, if anything. `Ok(Some(_))` is a
/// warning: a port name the host may not resolve.
fn parse_value(value: &str, ty: &str) -> Result<Option<String>, String> {
    if value.contains('\0') {
        return Err("filter error: filter value cannot contain a NUL byte (\\x00)".into());
    }
    let number = |ok: bool| {
        if ok {
            Ok(None)
        } else {
            Err(format!("{value} is not a valid number"))
        }
    };
    match ty {
        "INT8" | "INT16" | "INT32" | "INT64" | "FD" | "ERRNO" | "PID" | "DOUBLE" | "L4PROTO"
        | "FLAGS8" | "UINT8" | "ENUMFLAGS8" | "FLAGS16" | "UINT16" | "ENUMFLAGS16" | "FLAGS32"
        | "UINT32" | "MODE" | "ENUMFLAGS32" | "UID" | "GID" | "UINT64" | "RELTIME" | "ABSTIME" => {
            number(scanf_int(value))
        }
        "PORT" => {
            if value.is_empty()
                || value.bytes().all(|b| b.is_ascii_digit())
                || SERVICES.contains(&value)
            {
                Ok(None)
            } else {
                Ok(Some(format!(
                    "`{value}` is not a port number; the agent resolves it as a service name \
                     (getservbyname), and refuses the rule if its host does not know it"
                )))
            }
        }
        "CHARBUF" | "SOCKADDR" | "SOCKTUPLE" | "SOCKFAMILY" | "FSPATH" | "FSRELPATH"
        | "BYTEBUF" => Ok(None),
        "BOOL" => {
            if value == "true" || value == "false" {
                Ok(None)
            } else {
                Err(format!("filter error: unrecognized boolean value {value}"))
            }
        }
        "IPADDR" => parse_value(
            value,
            if value.contains('.') {
                "IPV4ADDR"
            } else {
                "IPV6ADDR"
            },
        ),
        "IPV4ADDR" => value
            .parse::<Ipv4Addr>()
            .map(|_| None)
            .map_err(|_| format!("unrecognized IPv4 address {value}")),
        "IPV6ADDR" => value
            .parse::<Ipv6Addr>()
            .map(|_| None)
            .map_err(|_| format!("unrecognized IPv6 address {value}")),
        "IPNET" => parse_value(
            value,
            if value.contains('.') {
                "IPV4NET"
            } else {
                "IPV6NET"
            },
        ),
        "IPV4NET" => {
            let Some((ip, mask)) = value.split_once('/') else {
                return Err(format!("unrecognized IP network {value}"));
            };
            if ip.parse::<Ipv4Addr>().is_err() {
                return Err(format!("unrecognized IP address {value}"));
            }
            if !scanf_int(mask) || mask.trim_start().starts_with('-') {
                return Err(format!("{mask} is not a valid number"));
            }
            match mask.trim().trim_start_matches('+').parse::<u64>() {
                Ok(m) if m <= 32 => Ok(None),
                _ => Err(format!("invalid netmask {mask}")),
            }
        }
        "IPV6NET" => {
            let Some((ip, mask)) = value.split_once('/') else {
                return Err(format!("unrecognized IPv6 network {value}"));
            };
            if ip.parse::<Ipv6Addr>().is_err() {
                return Err(format!("unrecognized IPv6 address {value}"));
            }
            match mask.parse::<u32>() {
                Ok(m) if m <= 128 => Ok(None),
                _ => Err(format!("invalid netmask {mask}")),
            }
        }
        other => Err(format!("wrong parameter type {other}")),
    }
}

/// A name a Falco list could have: `[A-Za-z_][A-Za-z0-9_]*`, with a letter
/// or `_` in it (so no number, and no IP address, ever is one).
fn is_list_name(value: &str) -> bool {
    let mut chars = value.chars();
    chars
        .next()
        .is_some_and(|first| first.is_ascii_alphabetic() || first == '_')
        && chars.all(|ch| ch.is_ascii_alphanumeric() || ch == '_')
}

/// `sinsp_utils::unhex`: an even number of hex digits.
fn is_hex(value: &str) -> bool {
    value.len().is_multiple_of(2) && value.bytes().all(|b| b.is_ascii_hexdigit())
}

/// The libsinsp check classes a source resolves names through, in order.
fn classes_for(catalog: &Catalog, source: &str) -> Vec<String> {
    #[cfg(test)]
    FIELD_SCANS.set(FIELD_SCANS.get() + 1);
    let plugin_classes = || {
        let mut seen: Vec<String> = Vec::new();
        for f in &catalog.fields {
            if matches!(f.origin.as_str(), "plugin" | "sysdig")
                && catalog.applies(f, source)
                && !seen.contains(&f.class)
            {
                seen.push(f.class.clone());
            }
        }
        seen
    };
    // A profile of `syscall` (`syscall+sysdig`), or a Sysdig source whose
    // fields include libsinsp's own (`windows`), resolves through libsinsp's
    // classes too, then the plugin and Sysdig classes of its own fields.
    if crate::catalog::display_source(source) == "syscall" || reads_libsinsp(catalog, source) {
        let mut out = catalog.classes.clone();
        out.extend(plugin_classes());
        out
    } else {
        let mut out = vec!["gen_event".to_string()];
        out.extend(plugin_classes());
        out
    }
}

/// Whether a Sysdig source's fields include a libsinsp field beyond the
/// generic event class (`proc.name` for `windows`).
fn reads_libsinsp(catalog: &Catalog, source: &str) -> bool {
    catalog
        .sysdig
        .get(source)
        .is_some_and(|sysdig| sysdig.reads_libsinsp)
}

/// Each class [`classes_for`] gives *source*, in its order, with the fields
/// of that class that apply to *source*, in catalog order: what [`resolve`]
/// tries. For a source the bundled catalog lists, it is built once, on first
/// use; each field a condition named scanned every field for each class
/// (ADR 0014, rule 2). Another source, or another catalog, is scanned.
fn class_fields(catalog: &Catalog, source: &str) -> std::borrow::Cow<'static, Classes> {
    type Table = HashMap<&'static str, OnceLock<Classes>>;
    static TABLE: OnceLock<Table> = OnceLock::new();
    let scan = || scan_classes(catalog, source);
    let bundled = Catalog::cached();
    if !std::ptr::eq(catalog, bundled) {
        return std::borrow::Cow::Owned(scan());
    }
    let table = TABLE.get_or_init(|| source_slots(bundled));
    match table.get(source) {
        Some(slot) => std::borrow::Cow::Borrowed(slot.get_or_init(scan)),
        None => std::borrow::Cow::Owned(scan()),
    }
}

/// An empty slot for each source *catalog* lists (every source its fields
/// apply to is one): the keys of the per-source tables, so that a source
/// from a user's rule never adds one.
pub(crate) fn source_slots<T>(catalog: &'static Catalog) -> HashMap<&'static str, OnceLock<T>> {
    catalog
        .sources
        .iter()
        .map(|s| (s.name.as_str(), OnceLock::new()))
        .collect()
}

/// [`class_fields`], from a scan of every field for each class.
fn scan_classes(catalog: &Catalog, source: &str) -> Classes {
    classes_for(catalog, source)
        .into_iter()
        .map(|class| {
            let fields = catalog
                .fields
                .iter()
                .enumerate()
                .filter(|(_, f)| f.class == class && catalog.applies(f, source))
                .map(|(i, _)| i)
                .collect();
            (class, fields)
        })
        .collect()
}

/// A source's classes and, for each, the indices of its fields that apply.
type Classes = Vec<(String, Vec<usize>)>;

#[cfg(test)]
thread_local! {
    /// Scans of the catalog's fields for a source's classes ([`classes_for`]).
    pub(crate) static FIELD_SCANS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
    /// Fields of a class read by [`resolve`] ([`ClassFields`]).
    pub(crate) static FIELDS_READ: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

/// What one class's `parse_field_name` returns for *full*: `-1` as `None`, a
/// length, or an exception.
enum ClassParse<'c> {
    NoMatch,
    Len(usize, &'c Field, Option<String>),
    Throw(String),
}

/// The fields of one class that apply to a source: indices into the
/// catalog's fields ([`class_fields`]), read where they are, so that a
/// [`resolve`] copies no list of them (ADR 0014, rule 1).
#[derive(Clone, Copy)]
struct ClassFields<'c, 's> {
    catalog: &'c Catalog,
    indices: &'s [usize],
}

impl<'c> ClassFields<'c, '_> {
    fn iter(self) -> impl Iterator<Item = &'c Field> {
        self.indices.iter().filter_map(move |&i| {
            #[cfg(test)]
            FIELDS_READ.set(FIELDS_READ.get() + 1);
            self.catalog.fields.get(i)
        })
    }

    fn first(self) -> Option<&'c Field> {
        self.iter().next()
    }
}

fn longest_prefix<'c>(fields: ClassFields<'c, '_>, full: &str) -> Option<&'c Field> {
    fields
        .iter()
        .filter(|f| full.starts_with(f.name.as_str()))
        .max_by_key(|f| f.name.len())
}

fn field_named<'c>(fields: ClassFields<'c, '_>, name: &str) -> Option<&'c Field> {
    fields.iter().find(|f| f.name == name)
}

/// `find_longest_matching_evt_param`.
fn longest_param<'c>(catalog: &'c Catalog, rest: &str) -> Option<&'c crate::catalog::Param> {
    let mut best: Option<&crate::catalog::Param> = None;
    for p in &catalog.params {
        if rest.starts_with(p.name.as_str()) && best.is_none_or(|b| p.name.len() > b.name.len()) {
            best = Some(p);
        }
    }
    best
}

fn class_parse<'c>(
    catalog: &'c Catalog,
    fields: ClassFields<'c, '_>,
    class: &str,
    full: &str,
    keyed_args: bool,
) -> ClassParse<'c> {
    let scan = ClassScan {
        catalog,
        fields,
        full,
        keyed_args,
    };
    match class {
        "event" => scan.event(),
        "thread" => scan.thread(),
        "fd" => scan.fd(),
        // Sysdig's own fields (`dns.response.domain[0]`) take their
        // argument as a plugin's do.
        _ if fields
            .first()
            .is_some_and(|f| matches!(f.origin.as_str(), "plugin" | "sysdig")) =>
        {
            plugin_parse(fields, full)
        }
        _ => scan.generic(),
    }
}

/// The text `class_parse` reads a field name from, and the class's fields.
struct ClassScan<'c, 'f, 's> {
    catalog: &'c Catalog,
    fields: ClassFields<'c, 'f>,
    full: &'s str,
    /// An event's arguments are named by the source's own agent, not by
    /// libsinsp's syscall table (`evt.arg[filename]` on `windows`).
    keyed_args: bool,
}

impl<'c> ClassScan<'c, '_, '_> {
    fn generic(&self) -> ClassParse<'c> {
        match longest_prefix(self.fields, self.full) {
            Some(f) => ClassParse::Len(f.name.len(), f, None),
            None => ClassParse::NoMatch,
        }
    }

    fn starts(&self, s: &str) -> bool {
        self.full.starts_with(s)
    }

    fn after(&self, name: &str) -> Option<u8> {
        self.full.as_bytes().get(name.len()).copied()
    }

    /// `full` starts with the field name being read, ASCII, and every offset
    /// below is past it (and past the ASCII byte `after` reads), or a `]`'s.
    fn from(&self, start: usize, end: usize) -> &str {
        crate::cut(self.full, start, end)
    }

    fn named(&self, name: &str) -> Option<&'c Field> {
        field_named(self.fields, name)
    }

    /// `evt.arg[n]`, `evt.rawarg.name` and `evt.around[n]`.
    fn event_arg(&self, name: &str, raw: bool) -> ClassParse<'c> {
        let full = self.full;
        let Some(field) = self.named(name) else {
            return ClassParse::NoMatch;
        };
        match self.after(name) {
            Some(b'[') => {
                if raw {
                    return ClassParse::Throw("evt.arg fields must be expressed explicitly".into());
                }
                let end = full.find(']').unwrap_or(full.len());
                let num = self.from(name.len() + 1, end.max(name.len() + 1));
                if name == "evt.around" {
                    if !scanf_int(num) {
                        return ClassParse::Throw(format!("{num} is not a valid number"));
                    }
                } else if !(scanf_int(num) || (self.keyed_args && !num.trim().is_empty())) {
                    return ClassParse::Throw(format!("{num} is not a valid number"));
                }
                ClassParse::Len((end + 1).min(full.len() + 1), field, None)
            }
            Some(b'.') => {
                if name == "evt.around" {
                    return ClassParse::Throw("wrong syntax for evt.around".into());
                }
                let rest = self.from(name.len() + 1, full.len());
                if self.keyed_args {
                    // The agent's own argument name: up to the first
                    // character no name holds.
                    let len = rest
                        .find(|c: char| !(c.is_ascii_alphanumeric() || c == '_'))
                        .unwrap_or(rest.len());
                    if len > 0 {
                        return ClassParse::Len(name.len() + len + 1, field, None);
                    }
                }
                match longest_param(self.catalog, rest) {
                    Some(p) => ClassParse::Len(
                        name.len() + p.name.len() + 1,
                        field,
                        raw.then(|| p.param_type.clone()),
                    ),
                    None => ClassParse::Throw(format!("unknown event argument {rest}")),
                }
            }
            _ => ClassParse::Throw(format!("filter syntax error: {full}")),
        }
    }

    fn event(&self) -> ClassParse<'c> {
        let full = self.full;
        if self.starts("evt.arg") && !self.starts("evt.args") {
            return self.event_arg("evt.arg", false);
        }
        if self.starts("evt.rawarg") {
            return self.event_arg("evt.rawarg", true);
        }
        if self.starts("evt.around") {
            return self.event_arg("evt.around", false);
        }
        if self.starts("evt.abspath") {
            let Some(field) = self.named("evt.abspath") else {
                return ClassParse::NoMatch;
            };
            let len = if self.starts("evt.abspath.src") || self.starts("evt.abspath.dst") {
                15
            } else {
                11
            };
            return ClassParse::Len(len, field, None);
        }
        if self.starts("evt.type.is") {
            let Some(field) = self.named("evt.type.is") else {
                return ClassParse::NoMatch;
            };
            // The Windows agent writes its own event names in brackets
            // (`evt.type.is[ReadFile]`), which libsinsp's table never holds.
            if self.keyed_args && self.after("evt.type.is") == Some(b'[') {
                return match full.find(']') {
                    Some(end) if end > "evt.type.is[".len() => {
                        ClassParse::Len(end + 1, field, None)
                    }
                    _ => ClassParse::Throw(format!("filter syntax error: {full}")),
                };
            }
            if self.after("evt.type.is") != Some(b'.') {
                return ClassParse::Throw(format!("filter syntax error: {full}"));
            }
            let itype = self.from("evt.type.is.".len(), full.len());
            let known = (!itype.is_empty() && itype.bytes().all(|b| b.is_ascii_digit()))
                || self.catalog.event(itype).is_some();
            return ClassParse::Len(if known { full.len() } else { 0 }, field, None);
        }
        self.generic()
    }

    /// `proc.apid[n]` and the other indexed ancestor fields.
    fn indexed_arg(&self, name: &str) -> ClassParse<'c> {
        let Some(field) = self.named(name) else {
            return ClassParse::NoMatch;
        };
        if self.after(name) == Some(b'[')
            && let Some(end) = self.full.find(']')
            && scanf_int(self.from(name.len() + 1, end))
        {
            return ClassParse::Len(end + 1, field, None);
        }
        ClassParse::Len(name.len(), field, None)
    }

    fn thread(&self) -> ClassParse<'c> {
        const INDEXED: &[&str] = &[
            "proc.apid",
            "proc.aname",
            "proc.aexepath",
            "proc.aexe",
            "proc.acmdline",
            "proc.aargs",
        ];
        let full = self.full;
        if self.starts("arg") {
            return ClassParse::Throw("filter error: proc.arg filter not implemented yet".into());
        }
        for name in INDEXED {
            if self.starts(name) {
                return self.indexed_arg(name);
            }
        }
        for name in ["proc.env", "proc.args", "proc.aenv"] {
            if self.starts(name) {
                if name == "proc.args" {
                    return self.indexed_arg(name);
                }
                let Some(field) = self.named(name) else {
                    return ClassParse::NoMatch;
                };
                if self.after(name) == Some(b'[')
                    && let Some(end) = self.from(name.len(), full.len()).find(']')
                {
                    return ClassParse::Len(name.len() + end + 1, field, None);
                }
                return ClassParse::Len(name.len(), field, None);
            }
        }
        if self.starts("thread.cgroup") && !self.starts("thread.cgroups") {
            let Some(field) = self.named("thread.cgroup") else {
                return ClassParse::NoMatch;
            };
            if self.after("thread.cgroup") != Some(b'.') {
                return ClassParse::Throw(format!("filter syntax error: {full}"));
            }
            let n = self
                .from("thread.cgroup.".len(), full.len())
                .bytes()
                .take_while(|b| b.is_ascii_alphabetic() || *b == b'_')
                .count();
            return ClassParse::Len(14 + n, field, None);
        }
        self.generic()
    }

    fn fd(&self) -> ClassParse<'c> {
        let full = self.full;
        if self.starts("fd.types") {
            let Some(field) = self.named("fd.types") else {
                return ClassParse::NoMatch;
            };
            if self.after("fd.types") == Some(b'[') {
                let end = full.find(']').unwrap_or(full.len());
                let num = self.from("fd.types[".len(), end.max("fd.types[".len()));
                if !scanf_int(num) {
                    return ClassParse::Throw(format!("{num} is not a valid number"));
                }
                return ClassParse::Len(end + 1, field, None);
            }
            return ClassParse::Len(8, field, None);
        }
        self.generic()
    }
}

/// `sinsp_filter_check_plugin::parse_field_name`.
fn plugin_parse<'c>(fields: ClassFields<'c, '_>, full: &str) -> ClassParse<'c> {
    let Some(field) = longest_prefix(fields, full) else {
        return ClassParse::NoMatch;
    };
    let res = field.name.len();
    let val = full.split(' ').next().unwrap_or(full).trim();
    let Some(arg_pos) = val.find('[') else {
        // A plugin's field takes its argument in brackets, never after a dot:
        // `entra.user.name` is no field (Sysdig: "nonexistent field"), not
        // `entra.user` misused.
        if val.as_bytes().get(res) == Some(&b'.') {
            return ClassParse::NoMatch;
        }
        if field.arg == ArgRule::Required {
            return ClassParse::Throw(format!(
                "filter '{val}': {} requires an argument but none provided",
                field.name
            ));
        }
        return ClassParse::Len(res, field, None);
    };
    if res != arg_pos {
        return ClassParse::NoMatch;
    }
    let argstart = arg_pos + 1;
    if argstart >= val.len() {
        return ClassParse::Throw(format!(
            "filter '{val}': {} terminates with incomplete argument brackets",
            field.name
        ));
    }
    // Past the `[` at `arg_pos`, to a `]`.
    let Some(arg_len) = crate::cut(val, argstart, val.len()).find(']') else {
        return ClassParse::Throw(format!(
            "filter '{val}': {} has unbalanced argument brackets",
            field.name
        ));
    };
    let arg = crate::cut(val, argstart, argstart + arg_len);
    if field.arg == ArgRule::None {
        return ClassParse::Throw(format!(
            "filter '{val}': {} does not allow nor require an argument but one is provided: {arg}",
            field.name
        ));
    }
    if field.arg_index && !field.arg_key {
        let message = if arg.is_empty() || (arg.len() > 1 && arg.starts_with('0')) {
            Some(" has an invalid index argument starting with 0: ")
        } else if !arg.bytes().all(|b| b.is_ascii_digit()) {
            Some(" has an invalid index argument not composed only by digits: ")
        } else if arg.parse::<u64>().is_err() {
            Some(" has an invalid index argument not representable on 64 bit: ")
        } else {
            None
        };
        if let Some(m) = message {
            return ClassParse::Throw(format!("filter {val} {}{m}{arg}", field.name));
        }
    }
    ClassParse::Len(arg_pos + arg_len + 2, field, None)
}

/// Resolve `name[arg]` for *source*, as `filter_check_list::new_filter_check_from_fldname`.
pub fn resolve<'c>(
    catalog: &'c Catalog,
    source: &str,
    name: &str,
    arg: Option<&str>,
) -> Result<Resolved<'c>, FieldError> {
    let full = match arg {
        Some(a) => format!("{name}[{a}]"),
        None => name.to_string(),
    };
    // A Sysdig source that reads libsinsp's event class but is not a profile
    // of `syscall` (`windows`) names its events' arguments itself.
    let keyed_args =
        crate::catalog::display_source(source) != "syscall" && reads_libsinsp(catalog, source);
    for (class, indices) in class_fields(catalog, source).iter() {
        let fields = ClassFields { catalog, indices };
        // The indices come from this catalog's own fields: none is missing.
        if indices.is_empty() {
            continue;
        }
        match class_parse(catalog, fields, class, &full, keyed_args) {
            ClassParse::NoMatch => {}
            ClassParse::Throw(message) => return Err(FieldError::Argument(message)),
            ClassParse::Len(len, field, ty) => {
                if len != full.len() {
                    // A prefix: the field itself is known when the parsed name is.
                    return Err(
                        if field.name == name
                            || full.starts_with(&format!("{}.", field.name)) && field.takes_arg()
                        {
                            FieldError::Argument(argument_message(field, arg, &full))
                        } else {
                            FieldError::Unknown
                        },
                    );
                }
                let ty = ty.unwrap_or_else(|| field.field_type.clone());
                return Ok(Resolved {
                    field,
                    ty,
                    list: field.list,
                });
            }
        }
    }
    Err(FieldError::Unknown)
}

fn argument_message(field: &Field, arg: Option<&str>, full: &str) -> String {
    match (field.arg, arg) {
        (ArgRule::None, Some(a)) => {
            format!("`{}` takes no argument, but `[{a}]` is given", field.name)
        }
        (_, Some(a)) if field.arg_index && !field.arg_key => {
            format!("`{}` takes a numeric index, not `{a}`", field.name)
        }
        _ => format!("`{full}` is not a valid use of `{}`", field.name),
    }
}

/// Everything the compiler needs around a condition.
pub struct Compiler<'c> {
    pub catalog: &'c Catalog,
    pub source: String,
    /// Report fields of the condition (false for a source the catalogue lacks).
    pub check_fields: bool,
    /// A Sysdig block's condition: a bare name in a value list may be one of
    /// the tenant's lists, which Sysdig expands before the agent compiles,
    /// and findings name sources as Sysdig does.
    pub sysdig: bool,
    /// The snapshotted tenants the rule deploys to ([`crate::Context::tenants`]):
    /// a tenant list's name in a value list is then known, or an error.
    pub tenants: Vec<(String, std::sync::Arc<opentide_core::sysdig::TenantNames>)>,
    /// The workspace's definitions ([`crate::Context::definitions`]): a list
    /// one of them defines for the rule's tenants is known.
    pub definitions: Option<std::sync::Arc<[opentide_core::sysdig::Definition]>>,
    /// The tenants the rule reaches (`Context::reached`); `None`:
    /// every tenant.
    pub reached: Option<Vec<String>>,
    pub findings: Vec<Finding>,
}

impl<'c> Compiler<'c> {
    pub fn new(catalog: &'c Catalog, source: &str) -> Self {
        Compiler {
            catalog,
            source: source.to_string(),
            check_fields: catalog.source(source).is_some(),
            sysdig: false,
            tenants: Vec::new(),
            definitions: None,
            reached: None,
            findings: Vec::new(),
        }
    }

    fn error(&mut self, code: &'static str, message: impl Into<String>, span: Span) {
        self.findings.push(Finding {
            code,
            level: Level::Error,
            message: message.into(),
            span,
            suggestion: None,
        });
    }

    fn warn(&mut self, code: &'static str, message: impl Into<String>, span: Span) {
        self.findings.push(Finding {
            code,
            level: Level::Warning,
            message: message.into(),
            span,
            suggestion: None,
        });
    }

    /// Compile a condition (or a macro's).
    pub fn condition(&mut self, expr: &Expr) {
        match expr {
            Expr::And(children, _) | Expr::Or(children, _) => {
                for c in children {
                    self.condition(c);
                }
            }
            Expr::Not(child, _) => self.condition(child),
            // A macro: resolved by Falco, checked where it is defined.
            Expr::Identifier(..) => {}
            Expr::Unary {
                left, op, op_span, ..
            } => {
                if let Some(check) = self.extract(left) {
                    self.compare(&check, op, *op_span);
                }
            }
            Expr::Binary {
                left,
                op,
                op_span,
                right,
                ..
            } => {
                if self.sysdig
                    && let (base, Some(modifier)) = split_op(op)
                {
                    self.error(
                        codes::FALCO_MODIFIER_UNSUPPORTED,
                        modifier_message(base, modifier),
                        *op_span,
                    );
                }
                let Some(check) = self.extract(left) else {
                    return;
                };
                if !self.compare(&check, op, *op_span) {
                    return;
                }
                // libsinsp refuses any operator but `=` on `evt.around`
                // when it reads a value (`evt.around[T] != D`), once, at the
                // operator. The field always has its argument here.
                if matches!(&**right, Expr::Value(..) | Expr::List(..))
                    && split_op(op).0 != "="
                    && check
                        .field
                        .as_deref()
                        .is_some_and(|f| f.starts_with("evt.around["))
                {
                    self.error(
                        codes::FALCO_OPERATOR_TYPE,
                        "evt.around supports only '=' comparison operator",
                        *op_span,
                    );
                }
                self.right_side(&check, op, right);
            }
            _ => {}
        }
    }

    /// `check_op_type_compatibility`; false when the operator is refused.
    fn compare(&mut self, check: &Check, op: &str, span: Span) -> bool {
        match comparable(op, &check.ty.name, check.ty.list) {
            Ok(()) => true,
            Err(message) => {
                let what = check.field.as_deref().unwrap_or("the transformed value");
                self.error(
                    codes::FALCO_OPERATOR_TYPE,
                    format!("{message} (`{what}` is {})", describe(&check.ty)),
                    span,
                );
                false
            }
        }
    }

    fn right_side(&mut self, check: &Check, op: &str, right: &Expr) {
        if let Expr::Transformer { .. } | Expr::Field { .. } = right {
            self.right_field(check, op, right);
            return;
        }
        self.right_values(check, op, right);
    }

    /// A field or a transformer on the right of a comparison.
    fn right_field(&mut self, check: &Check, op: &str, right: &Expr) {
        let Some(rhs) = self.extract(right) else {
            return;
        };
        let span = right.span();
        let (base, _) = split_op(op);
        if matches!(base, "pmatch" | "regex") {
            self.error(
                codes::FALCO_RHS_FIELD,
                format!("operator '{base}' doesn't support right-hand side fields"),
                span,
            );
        } else if NET_TYPES.contains(&check.ty.name.as_str()) {
            self.error(
                codes::FALCO_RHS_FIELD,
                "field type 'IPNET' doesn't support right-hand side fields",
                span,
            );
        } else if check.no_rhs {
            self.error(
                codes::FALCO_RHS_FIELD,
                format!(
                    "field '{}' doesn't support right-hand side fields",
                    check.field.as_deref().unwrap_or("NA")
                ),
                span,
            );
        } else if rhs.no_rhs {
            self.error(
                codes::FALCO_RHS_FIELD,
                format!(
                    "field '{}' can't be used as a right-hand side field",
                    rhs.field.as_deref().unwrap_or("NA")
                ),
                span,
            );
        } else if check.ty != rhs.ty {
            self.error(
                codes::FALCO_RHS_FIELD,
                format!(
                    "field '{}' has type '{}' while the right-hand side field '{}' has incompatible type '{}'",
                    check.field.as_deref().unwrap_or("NA"),
                    describe(&check.ty),
                    rhs.field.as_deref().unwrap_or("NA"),
                    describe(&rhs.ty)
                ),
                span,
            );
        }
    }

    /// Whether the snapshot decides the list name `value`: with a snapshot,
    /// a list each tenant defines is no value to check, and one some lack is
    /// an error naming them inside a value list (sysdig-1.1 1.7). `false`:
    /// no snapshot.
    fn snapshot_list(&mut self, value: &str, span: Span, in_list: bool) -> bool {
        if self.tenants.is_empty() {
            return false;
        }
        let lacking: Vec<String> = self
            .tenants
            .iter()
            .filter(|(_, names)| !names.lists.contains_key(value))
            .map(|(tenant, _)| tenant.clone())
            .collect();
        if in_list && !lacking.is_empty() {
            let lacking: Vec<&str> = lacking.iter().map(String::as_str).collect();
            self.error(
                codes::FALCO_UNKNOWN_LIST,
                format!(
                    "`{value}` is not a list of this block nor of the snapshot of {}: it is compared as the value '{value}'",
                    crate::tenants_shown(&lacking)
                ),
                span,
            );
        }
        true
    }

    /// Whether the workspace's definitions decide the list name `value`
    /// (sysdig-1.1 1.13): one that deploys to the rule's tenants is
    /// known; one that does not is `sysdig_falco_not_deployed` inside a value
    /// list. `false`: no definition has the name.
    fn workspace_list(&mut self, value: &str, span: Span, in_list: bool) -> bool {
        let reached: Option<Vec<&str>> = self
            .reached
            .as_ref()
            .map(|r| r.iter().map(String::as_str).collect());
        let lacking: Vec<String> = match crate::workspace_verdict(
            self.definitions.as_deref().unwrap_or_default(),
            &self.tenants,
            opentide_core::sysdig::DefinitionKind::List,
            value,
            reached,
        ) {
            crate::WorkspaceName::Undefined => return false,
            crate::WorkspaceName::Deployed => return true,
            crate::WorkspaceName::NotDeployed(tenants) => {
                tenants.into_iter().map(str::to_owned).collect()
            }
        };
        if in_list {
            let lacking: Vec<&str> = lacking.iter().map(String::as_str).collect();
            self.error(
                codes::SYSDIG_FALCO_NOT_DEPLOYED,
                crate::not_deployed(value, "list", &lacking),
                span,
            );
        }
        true
    }

    /// The values on the right of a comparison.
    fn right_values(&mut self, check: &Check, op: &str, right: &Expr) {
        let values: Vec<(String, Span)> = match right {
            Expr::Value(v, s) => vec![(v.clone(), *s)],
            Expr::List(values, _) => values.clone(),
            _ => Vec::new(),
        };
        let (base, _) = split_op(op);
        let in_list = matches!(right, Expr::List(..));
        let list_operator = in_list || opentide_core::falco::LIST_OPERATORS.contains(&base);
        for (value, span) in values {
            // In a Sysdig rule, a name in a value position that the field's
            // type cannot hold cleanly is most likely a tenant list
            // (`fd.sip in (c2_server_ip_list)`): Sysdig expands tenant lists
            // before the agent compiles the rule, and the block's and the
            // default rules' lists are expanded already. So it is not a value
            // of the wrong type, but a list the condition depends on, which
            // `falco_unknown_list` reports as a warning (sysdig-1.1) until the
            // tenant's lists are known. A bare right-hand side has that
            // warning from the loader's checks already.
            if self.sysdig
                && list_operator
                && is_list_name(&value)
                && !matches!(parse_value(&value, &check.ty.name), Ok(None))
            {
                // A workspace list definition (sysdig-1.1 1.13) comes
                // before the snapshot: one that deploys to the rule's
                // tenants is known; one that does not is an error.
                if self.workspace_list(&value, span, in_list) {
                    continue;
                }
                // With a snapshot the tenants' lists are known (sysdig-1.1 1.7).
                if self.snapshot_list(&value, span, in_list) {
                    continue;
                }
                if in_list {
                    self.warn(
                        codes::FALCO_UNKNOWN_LIST,
                        format!(
                            "`{value}` is not a list of this block or of the Falco default rules: on Sysdig it must be a tenant list, or it is compared as the value '{value}'"
                        ),
                        span,
                    );
                }
                continue;
            }
            self.value_warnings(base, &value, span);
            if matches!(base, "bcontains" | "bstartswith") {
                if !is_hex(&value) {
                    self.error(
                        codes::FALCO_VALUE_TYPE,
                        "filter error: bcontains and bstartswith operator support hex strings only",
                        span,
                    );
                }
                continue;
            }
            match parse_value(&value, &check.ty.name) {
                Ok(None) => {}
                Ok(Some(warning)) => self.warn(codes::FALCO_VALUE_TYPE, warning, span),
                Err(message) => {
                    self.error(
                        codes::FALCO_VALUE_TYPE,
                        format!(
                            "{message}: `{}` is {}",
                            check.field.as_deref().unwrap_or("the value"),
                            describe(&check.ty)
                        ),
                        span,
                    );
                    continue;
                }
            }
            if base == "regex"
                && let Err(e) = regex::Regex::new(&value)
            {
                let first = e
                    .to_string()
                    .lines()
                    .last()
                    .unwrap_or("")
                    .trim()
                    .to_string();
                self.error(
                    codes::FALCO_INVALID_REGEX,
                    format!("invalid regex pattern: {first}"),
                    span,
                );
            }
            if check.plain.as_deref() == Some("evt.type") {
                self.event_value(&value, span);
            }
        }
    }

    fn event_value(&mut self, value: &str, span: Span) {
        if crate::catalog::display_source(&self.source) != "syscall" {
            return;
        }
        if self.catalog.event(value).is_some() || self.catalog.syscalls.contains(value) {
            return;
        }
        // On a Sysdig agent an event type libsinsp's table lacks may be the
        // agent's own (Sysdig's rules write `evt.type = dns`, which no
        // reference documents): a warning (sysdig-1.1), not Falco's refusal.
        let sysdig = self.source != crate::catalog::display_source(&self.source);
        let mut f = Finding {
            code: codes::FALCO_UNKNOWN_EVENT,
            level: if sysdig { Level::Warning } else { Level::Error },
            message: if sysdig {
                format!(
                    "unknown event type {value}: not in libsinsp's event table, so only a Sysdig agent can know it"
                )
            } else {
                format!("unknown event type {value}")
            },
            span,
            suggestion: None,
        };
        let names = self
            .catalog
            .events()
            .chain(self.catalog.syscalls.iter().map(String::as_str));
        f.suggestion = crate::near_miss(value, names);
        self.findings.push(f);
    }

    /// libsinsp's compile warnings on a constant value.
    fn value_warnings(&mut self, base: &str, value: &str, span: Span) {
        let nospaces: String = value.chars().filter(|c| !c.is_whitespace()).collect();
        if base == "regex"
            && let Some(message) = regex_simplifiable(value)
        {
            self.warn(codes::FALCO_REGEX_SIMPLE, message, span);
        }
        // A field name (resolved exactly), used as a string by mistake.
        let (fname, farg) = match nospaces.split_once('[') {
            Some((n, rest)) => match rest.strip_suffix(']') {
                Some(arg) => (n, Some(arg)),
                None => (nospaces.as_str(), None),
            },
            None => (nospaces.as_str(), None),
        };
        if fname.contains('.') && resolve(self.catalog, &self.source, fname, farg).is_ok() {
            self.warn(
                codes::FALCO_FIELD_AS_VALUE,
                format!("'{value}' may be a valid field misused as a const string value: compare with val({nospaces})"),
                span,
            );
        }
        for t in std::iter::once("val").chain(TRANSFORMERS.iter().copied()) {
            if nospaces.len() >= t.len() + 2
                && nospaces.starts_with(t)
                && nospaces.as_bytes()[t.len()] == b'('
                && nospaces.ends_with(')')
            {
                self.warn(
                    codes::FALCO_TRANSFORMER_AS_VALUE,
                    format!(
                        "'{value}' may be a valid field transformer misused as a const string value"
                    ),
                    span,
                );
            }
        }
    }

    /// Compile an extraction: a field, a transformer, a literal, a list.
    fn extract(&mut self, expr: &Expr) -> Option<Check> {
        match expr {
            Expr::Field {
                name,
                arg,
                name_span,
                span,
            } => self.field(name, arg.as_deref(), *name_span, *span),
            Expr::Value(..) => Some(literal(false)),
            Expr::List(..) => Some(literal(true)),
            Expr::TransformerList(children, _) => {
                for c in children {
                    self.extract(c)?;
                }
                Some(literal(true))
            }
            Expr::Transformer {
                name,
                values,
                arg,
                span,
            } => self.transformer(name, values, arg.as_deref(), *span),
            _ => None,
        }
    }

    /// An output token (`%field`, `%tolower(field)`): compiles as libsinsp's
    /// formatter compiles it, where a filter-only field is refused. True when
    /// it compiles (warnings aside).
    pub fn output_token(&mut self, expr: &Expr) -> bool {
        if let Expr::Field {
            name,
            arg,
            name_span,
            ..
        } = expr
            && let Ok(r) = resolve(self.catalog, &self.source, name, arg.as_deref())
            && r.field.filter_only
        {
            self.error(
                codes::FALCO_OUTPUT_SYNTAX,
                format!("{name} is filter only and cannot be used as a display field"),
                *name_span,
            );
            return false;
        }
        let check = self.extract(expr);
        check.is_some() && !self.findings.iter().any(|f| f.level == Level::Error)
    }

    fn field(
        &mut self,
        name: &str,
        arg: Option<&str>,
        name_span: Span,
        span: Span,
    ) -> Option<Check> {
        if !self.check_fields {
            return None;
        }
        match resolve(self.catalog, &self.source, name, arg) {
            Ok(r) => {
                if r.field.deprecated {
                    self.warn(
                        codes::FALCO_DEPRECATED_FIELD,
                        deprecated_message(&r.field.name),
                        name_span,
                    );
                }
                let full = match arg {
                    Some(a) => format!("{name}[{a}]"),
                    None => name.to_string(),
                };
                Some(Check {
                    original: Ty::new(&r.ty, r.list),
                    ty: Ty::new(&r.ty, r.list),
                    no_rhs: r.field.no_rhs,
                    no_transformer: r.field.no_transformer,
                    field: Some(full),
                    plain: (arg.is_none()).then(|| r.field.name.clone()),
                })
            }
            Err(FieldError::Argument(message)) => {
                self.error(codes::FALCO_FIELD_ARGUMENT, message, span);
                None
            }
            Err(FieldError::Unknown) => {
                let f =
                    crate::check::unknown_field_finding(name, &self.source, self.sysdig, name_span);
                self.findings.push(f);
                None
            }
        }
    }

    fn transformer(
        &mut self,
        name: &str,
        values: &[Expr],
        arg: Option<&str>,
        span: Span,
    ) -> Option<Check> {
        let mut args = Vec::new();
        for v in values {
            args.push(self.extract(v)?);
        }
        if name == "val" {
            if arg.is_some() {
                self.error(
                    codes::FALCO_TRANSFORMER,
                    "filter error: transformer 'val' does not support field arguments",
                    span,
                );
                return None;
            }
            return args.pop();
        }
        if args.len() == 1 {
            return self.unary_transformer(name, arg, span, args.pop()?);
        }
        // Multivalue transformers read their arguments' untransformed types.
        let types: Vec<&Ty> = args.iter().map(|a| &a.original).collect();
        if let Some(message) = multivalue_problem(name, arg, &types) {
            self.error(codes::FALCO_TRANSFORMER, message, span);
            return None;
        }
        let list = name == "getopt" && arg.is_none();
        Some(Check {
            original: Ty::new("CHARBUF", false),
            ty: Ty::new("CHARBUF", list),
            no_rhs: false,
            no_transformer: false,
            field: None,
            plain: None,
        })
    }

    /// A transformer applied to the one argument `check`.
    fn unary_transformer(
        &mut self,
        name: &str,
        arg: Option<&str>,
        span: Span,
        mut check: Check,
    ) -> Option<Check> {
        if arg.is_some() {
            self.error(
                codes::FALCO_TRANSFORMER,
                format!("filter error: transformer '{name}' does not support field arguments"),
                span,
            );
            return None;
        }
        if !matches!(name, "toupper" | "tolower" | "b64" | "basename" | "len") {
            self.error(
                codes::FALCO_TRANSFORMER,
                format!(
                    "unknown field transfomer '{name}': `{name}()` takes more than one argument"
                ),
                span,
            );
            return None;
        }
        if check.no_transformer {
            self.error(
                codes::FALCO_TRANSFORMER,
                format!(
                    "field '{}' does not support transformers",
                    check.field.as_deref().unwrap_or("NA")
                ),
                span,
            );
            return None;
        }
        let t = check.ty.name.as_str();
        let new = match name {
            "tolower" | "toupper" | "basename" if STRING_TYPES.contains(&t) => {
                Some(check.ty.clone())
            }
            "b64" if matches!(t, "CHARBUF" | "BYTEBUF") => Some(check.ty.clone()),
            "len" if check.ty.list => Some(Ty::new("UINT64", false)),
            "len" if matches!(t, "CHARBUF" | "BYTEBUF" | "FSPATH" | "FSRELPATH") => {
                Some(Ty::new("UINT64", false))
            }
            _ => None,
        };
        let Some(ty) = new else {
            self.error(
                codes::FALCO_TRANSFORMER,
                format!(
                    "can't add field transformer: type '{}' is not supported by '{name}' transformer applied on {}field '{}'",
                    check.ty.name,
                    if check.ty.list { "list " } else { "" },
                    check.field.as_deref().unwrap_or("NA")
                ),
                span,
            );
            return None;
        };
        check.ty = ty;
        check.plain = None;
        Some(check)
    }
}

/// Why a transformer of several arguments (`types`, untransformed) cannot be
/// applied, if it cannot.
fn multivalue_problem(name: &str, arg: Option<&str>, types: &[&Ty]) -> Option<&'static str> {
    match name {
        "join" => {
            if types.len() != 2 {
                Some("join() requires exactly 2 arguments: separator and list")
            } else if types[0].list {
                Some("join() first argument (separator) must be a single value, not a list")
            } else if !types[1].list {
                Some("join() second argument must be a list")
            } else if arg.is_some() {
                Some("transformer 'join' does not support field arguments")
            } else {
                None
            }
        }
        "concat" => {
            if types.len() < 2 {
                Some("concat() requires at least 2 arguments")
            } else if types.iter().any(|t| t.name != "CHARBUF" || t.list) {
                Some("concat() arguments must be strings")
            } else if arg.is_some() {
                Some("transformer 'concat' does not support field arguments")
            } else {
                None
            }
        }
        "getopt" => {
            if types.len() != 2 {
                Some("getopt() requires exactly 2 arguments: args list and optstring")
            } else if !types[0].list {
                Some("getopt() first argument must be a list")
            } else if types[1].list {
                Some("getopt() second argument (optstring) must be a single value")
            } else if types[0].name != "CHARBUF" || types[1].name != "CHARBUF" {
                Some("getopt() arguments must be strings")
            } else if arg.is_some_and(|a| a.len() != 1) {
                Some("getopt() field argument must be a single option character")
            } else {
                None
            }
        }
        _ => Some("unknown multivalue transformer"),
    }
}

fn literal(list: bool) -> Check {
    Check {
        original: Ty::new("CHARBUF", list),
        ty: Ty::new("CHARBUF", list),
        no_rhs: false,
        no_transformer: false,
        field: None,
        plain: None,
    }
}

fn describe(ty: &Ty) -> String {
    let name = match ty.name.as_str() {
        "CHARBUF" => "a string",
        "FSPATH" | "FSRELPATH" => "a path",
        "BYTEBUF" => "a buffer",
        "BOOL" => "a boolean",
        t if NUMERIC.contains(&t) => "a number",
        t if NET_TYPES.contains(&t) => "a network",
        t if IP_TYPES.contains(&t) => "an IP address",
        _ => "typed",
    };
    format!(
        "{name} ({}{})",
        ty.name,
        if ty.list { ", list" } else { "" }
    )
}

/// Falco's deprecation text (`falco_load_result.cpp`).
pub fn deprecated_message(field: &str) -> String {
    if field == "evt.dir" {
        "`evt.dir` is deprecated: due to the drop of enter events, 'evt.dir = <' always evaluates \
         to true, and 'evt.dir = >' always evaluates to false. The rule expression can be \
         simplified by removing the condition on 'evt.dir'"
            .into()
    } else if field.starts_with("evt.latency") || field == "evt.wait_latency" {
        format!("`{field}` is deprecated: field is not available due to the drop of enter events.")
    } else {
        format!("`{field}` is deprecated")
    }
}

/// `check_warnings_regex_value`: the message when a plain operator could do
/// what the regex does.
pub fn regex_simplifiable(v: &str) -> Option<String> {
    const SPECIAL: &[u8] = b".+*?^$()[]{}|\\";
    const OCCURRENCE: &[u8] = b"+*?";
    let b = v.as_bytes();
    let len = b.len();
    let mut i = 0;
    while i < len {
        if (i == 0 && b[i] == b'^') || (i == len - 1 && b[i] == b'$') {
            i += 1;
            continue;
        }
        if ((i == 0 && len > 1) || (len >= 2 && i == len - 2))
            && b[i] == b'.'
            && i + 1 < len
            && OCCURRENCE.contains(&b[i + 1])
        {
            i += 2;
            continue;
        }
        if SPECIAL.contains(&b[i]) {
            return None;
        }
        i += 1;
    }
    Some(format!(
        "regex check with '{v}' may be optimized with simpler operators such as '=', 'contains', 'startswith', 'endswith'"
    ))
}

/// Syntax only recent libsinsp releases parse, with the release that added
/// it: operator modifiers, `join`, `concat`, `getopt`, and a field argument on
/// a transformer. An older Falco or Sysdig agent refuses the rule.
///
/// `modifiers` false leaves operator modifiers out: a Sysdig block refuses
/// them outright (`falco_modifier_unsupported`).
pub fn newer_syntax(expr: &Expr, modifiers: bool, out: &mut Vec<(Span, String)>) {
    fn needs(out: &mut Vec<(Span, String)>, span: Span, what: &str, version: &str) {
        out.push((
            span,
            format!("{what} needs libsinsp {version} or later: an older Falco or Sysdig agent refuses the rule"),
        ));
    }
    fn walk(e: &Expr, modifiers: bool, out: &mut Vec<(Span, String)>) {
        match e {
            Expr::And(c, _) | Expr::Or(c, _) | Expr::TransformerList(c, _) => {
                for x in c {
                    walk(x, modifiers, out);
                }
            }
            Expr::Not(c, _) => walk(c, modifiers, out),
            Expr::Unary { left, .. } => walk(left, modifiers, out),
            Expr::Binary {
                left,
                op,
                op_span,
                right,
                ..
            } => {
                if modifiers && let Some((_, modifier)) = op.split_once(' ') {
                    needs(
                        out,
                        *op_span,
                        &format!("the `{modifier}` operator modifier"),
                        "0.25.0",
                    );
                }
                walk(left, modifiers, out);
                walk(right, modifiers, out);
            }
            Expr::Transformer {
                name,
                values,
                arg,
                span,
            } => {
                match name.as_str() {
                    "join" | "concat" => needs(out, *span, &format!("`{name}()`"), "0.24.0"),
                    "getopt" => needs(out, *span, "`getopt()`", "0.25.0"),
                    _ => {}
                }
                if arg.is_some() && name != "getopt" {
                    needs(out, *span, "a field argument on a transformer", "0.25.0");
                }
                for x in values {
                    walk(x, modifiers, out);
                }
            }
            _ => {}
        }
    }
    walk(expr, modifiers, out);
}

/// Falco's rule-loader warning on a `<NA>` comparison of `ka.` and `jevt.`
/// fields (`LOAD_UNSAFE_NA_CHECK`).
pub fn unsafe_na_checks(expr: &Expr, out: &mut Vec<Span>) {
    match expr {
        Expr::And(c, _) | Expr::Or(c, _) => c.iter().for_each(|e| unsafe_na_checks(e, out)),
        Expr::Not(c, _) => unsafe_na_checks(c, out),
        Expr::Binary {
            left, op, right, ..
        } => {
            let unsafe_field = matches!(&**left, Expr::Field { name, .. } if name.starts_with("ka.") || name.starts_with("jevt."));
            let equality = matches!(
                op.as_str(),
                "==" | "=" | "!=" | "in" | "intersects" | "pmatch"
            );
            if unsafe_field && equality {
                match &**right {
                    Expr::Value(v, s) if v == "<NA>" => out.push(*s),
                    Expr::List(values, _) => {
                        out.extend(values.iter().filter(|(v, _)| v == "<NA>").map(|(_, s)| *s));
                    }
                    _ => {}
                }
            }
        }
        _ => {}
    }
}

/// The longest prefix of *rest* that parses as a field or transformer (the
/// formatter shrinks the text from the end until one compiles).
pub fn output_prefixes(rest: &str) -> Vec<(Expr, usize)> {
    let mut found = Vec::new();
    let mut size = rest.len();
    while size > 0 {
        // Read off the tree of the prefix (#1612).
        if let Some((e, consumed)) = rest.get(..size).and_then(crate::lower::operand) {
            found.push((e, consumed));
            // Every longer prefix parsed to the same token.
            size = consumed.min(size);
        }
        size -= 1;
    }
    found
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::collections::BTreeSet;

    /// A plugin source resolves names through `gen_event` and the classes
    /// of its own plugin and Sysdig fields, each once: a Sysdig source's
    /// classes include Sysdig's own (`ct.targetaccountid`), and never one
    /// whose fields belong to another source (#3446).
    #[test]
    fn a_source_has_its_own_classes_once() {
        let catalog = Catalog::cached();
        for source in ["awscloudtrail", "aws_cloudtrail", "k8s_audit", "okta"] {
            let classes = classes_for(catalog, source);
            assert_eq!(classes.first().map(String::as_str), Some("gen_event"));
            let unique: BTreeSet<&String> = classes.iter().collect();
            assert_eq!(unique.len(), classes.len(), "{source}: {classes:?}");
            for class in &classes[1..] {
                assert!(
                    catalog
                        .fields
                        .iter()
                        .any(|f| &f.class == class && catalog.applies(f, source)),
                    "{source}: {class} has no field of the source"
                );
            }
        }
        // A Sysdig-only field resolves, though the plugin's `ct.request`
        // is a prefix of it in the same class; under the plugin's source it
        // is not a field.
        for name in ["ct.request.rolename", "ct.targetaccountid", "ct.db"] {
            assert!(
                resolve(catalog, "awscloudtrail", name, None).is_ok(),
                "{name}"
            );
            assert!(
                resolve(catalog, "aws_cloudtrail", name, None).is_err(),
                "{name}"
            );
        }
        assert!(resolve(catalog, "awscloudtrail", "ct.request", None).is_ok());
        assert!(resolve(catalog, "awscloudtrail", "ct.time", None).is_err());
    }

    /// A source's classes and fields, kept from their first use, are what a
    /// scan gives: for every source the catalog lists, and one it does not.
    #[test]
    fn the_kept_classes_are_what_a_scan_gives() {
        let catalog = Catalog::cached();
        let mut sources: Vec<&str> = catalog.sources.iter().map(|s| s.name.as_str()).collect();
        sources.extend(["no_such_source", "*", ""]);
        for source in sources {
            assert_eq!(
                *class_fields(catalog, source),
                scan_classes(catalog, source),
                "{source}"
            );
            assert_eq!(
                *class_fields(catalog, source),
                scan_classes(catalog, source),
                "{source}"
            );
        }
    }

    /// Every source a field applies to is one the catalog lists: the
    /// per-source tables have a slot for each.
    #[test]
    fn every_field_source_has_a_slot() {
        let catalog = Catalog::cached();
        let slots = source_slots::<()>(catalog);
        for f in &catalog.fields {
            for s in f.sources.iter().filter(|s| *s != "*") {
                assert!(slots.contains_key(s.as_str()), "{}: {s}", f.name);
            }
        }
    }

    /// A field a condition names is resolved against its source's classes,
    /// kept: the catalog's fields are scanned once per source, not for each
    /// field (ADR 0014, rule 7).
    #[test]
    fn resolving_fields_scans_the_catalog_once_per_source() {
        let catalog = Catalog::cached();
        let _ = resolve(catalog, "syscall", "proc.name", None);
        let scans = FIELD_SCANS.get();
        for name in ["proc.name", "fd.name", "evt.type", "proc.nmae", "user.name"] {
            let _ = resolve(catalog, "syscall", name, None);
        }
        assert_eq!(FIELD_SCANS.get() - scans, 0);
    }

    /// A resolve reads each field of the classes it tries once, where the
    /// catalog keeps it: it copies no list of a class's fields first, which
    /// read every field once more (ADR 0014, rules 1 and 7).
    #[test]
    fn resolving_a_field_reads_each_field_once() {
        let catalog = Catalog::cached();
        let classes = class_fields(catalog, "syscall");
        for name in [
            "proc.name",
            "fd.name",
            "evt.type",
            "proc.nmae",
            "user.name",
            "k8s.ns.name",
        ] {
            let resolved = resolve(catalog, "syscall", name, None);
            // The fields of the classes tried, up to the one that holds the
            // field or every class when none does, and the first of each
            // once more (whether its class comes from a plugin).
            let mut bound = 0;
            for (_, indices) in classes.iter() {
                bound += indices.len() + 1;
                if let Ok(r) = &resolved
                    && indices.iter().any(|&i| {
                        catalog
                            .fields
                            .get(i)
                            .is_some_and(|f| std::ptr::eq(f, r.field))
                    })
                {
                    break;
                }
            }
            FIELDS_READ.set(0);
            let _ = resolve(catalog, "syscall", name, None);
            let read = FIELDS_READ.get();
            assert!(
                read > 0 && read <= bound,
                "{name}: {read} fields read, {bound} tried"
            );
        }
    }
    use crate::lower::parse_plain as parse;

    fn codes(text: &str, source: &str) -> Vec<&'static str> {
        let c = Catalog::cached();
        let mut comp = Compiler::new(c, source);
        comp.condition(&parse(text).unwrap());
        comp.findings.iter().map(|f| f.code).collect()
    }

    /// #3493 (c): with a snapshot, a tenant list's name in a Sysdig value
    /// position is an error naming the tenants that lack it, and only when
    /// it is written in a list `(...)`: a bare name after a list operator
    /// (`pmatch`) is no list of values, so the loader's check holds it, and
    /// a list every tenant defines is no finding.
    #[test]
    fn a_snapshot_reports_a_missing_tenant_list_only_in_a_value_list() {
        let names = |lists: &[&str]| {
            std::sync::Arc::new(opentide_core::sysdig::TenantNames {
                lists: lists
                    .iter()
                    .map(|n| ((*n).to_owned(), vec!["10.0.0.1".to_owned()]))
                    .collect(),
                ..opentide_core::sysdig::TenantNames::default()
            })
        };
        let found = |text: &str, tenants: &[(&str, &[&str])]| {
            let mut comp = Compiler::new(Catalog::cached(), "syscall");
            comp.sysdig = true;
            comp.tenants = tenants
                .iter()
                .map(|(t, lists)| ((*t).to_owned(), names(lists)))
                .collect();
            comp.condition(&parse(text).unwrap());
            comp.findings
                .iter()
                .map(|f| (f.code, f.level, f.message.clone()))
                .collect::<Vec<_>>()
        };
        let tenants: &[(&str, &[&str])] = &[("eu3", &["c2_servers"]), ("us2", &[])];
        // In a list, a name one tenant lacks is an error naming that tenant.
        let in_list = found("fd.sip in (c2_servers)", tenants);
        assert_eq!(in_list.len(), 1, "{in_list:?}");
        assert_eq!(in_list[0].0, codes::FALCO_UNKNOWN_LIST);
        assert_eq!(in_list[0].1, Level::Error);
        assert!(in_list[0].2.contains("us2"), "{}", in_list[0].2);
        assert!(!in_list[0].2.contains("eu3"), "{}", in_list[0].2);
        // Bare after a list operator: no finding from the compiler.
        let bare = found("fd.sip pmatch c2_servers", tenants);
        assert!(
            bare.iter().all(|f| f.0 != codes::FALCO_UNKNOWN_LIST),
            "a bare name is the loader's: {bare:?}"
        );
        // A list every tenant defines is known.
        assert_eq!(
            found("fd.sip in (c2_servers)", &[("eu3", &["c2_servers"])]),
            []
        );
    }

    #[test]
    fn fields_resolve_with_their_arguments() {
        let c = Catalog::cached();
        for ok in [
            "proc.aname[2]",
            "proc.aname",
            "evt.arg.flags",
            "evt.arg[0]",
            "evt.rawarg.res",
            "evt.type.is.open",
            "proc.env[HOME]",
            "thread.cgroup.cpuset",
            "fd.types[0]",
            "evt.abspath.src",
        ] {
            let (n, a) = match ok.split_once('[') {
                Some((n, a)) => (n, Some(a.trim_end_matches(']'))),
                None => (ok, None),
            };
            assert!(resolve(c, "syscall", n, a).is_ok(), "{ok}");
        }
        assert!(matches!(
            resolve(c, "syscall", "proc.name", Some("2")),
            Err(FieldError::Argument(_))
        ));
        assert!(matches!(
            resolve(c, "syscall", "evt.arg.nosuchparam", None),
            Err(FieldError::Argument(_))
        ));
        assert!(matches!(
            resolve(c, "syscall", "proc.nmae", None),
            Err(FieldError::Unknown)
        ));
        assert_eq!(
            resolve(c, "syscall", "evt.rawarg.res", None).unwrap().ty,
            "ERRNO"
        );
        assert!(resolve(c, "k8s_audit", "ka.uri.param", Some("key")).is_ok());
        assert!(matches!(
            resolve(c, "k8s_audit", "ka.uri.param", None),
            Err(FieldError::Argument(_))
        ));
    }

    #[test]
    fn operators_values_and_transformers() {
        assert!(codes("proc.pid = 1 and proc.name contains x", "syscall").is_empty());
        assert_eq!(
            codes("proc.pid contains 1", "syscall"),
            [codes::FALCO_OPERATOR_TYPE]
        );
        assert_eq!(
            codes("proc.pid = abc", "syscall"),
            [codes::FALCO_VALUE_TYPE]
        );
        assert_eq!(
            codes("fd.net = 10.0.0.1", "syscall"),
            [codes::FALCO_VALUE_TYPE]
        );
        assert!(codes("fd.net = 10.0.0.0/8", "syscall").is_empty());
        assert_eq!(
            codes("evt.type = opne", "syscall"),
            [codes::FALCO_UNKNOWN_EVENT]
        );
        assert!(codes("evt.type in (open, execve)", "syscall").is_empty());
        assert_eq!(
            codes("tolower(proc.pid) = 1", "syscall"),
            [codes::FALCO_TRANSFORMER]
        );
        assert!(codes("len(proc.name) > 3", "syscall").is_empty());
        // The multivalue transformers on what each takes.
        assert!(codes("getopt((proc.name, proc.pname), \"nt:\")[t] = x", "syscall").is_empty());
        assert_eq!(
            codes("getopt(proc.args)[t] = x", "syscall"),
            [codes::FALCO_TRANSFORMER]
        );
        assert_eq!(
            codes("proc.name pmatch val(proc.pname)", "syscall"),
            [codes::FALCO_RHS_FIELD]
        );
        assert_eq!(
            codes("proc.name = val(proc.pid)", "syscall"),
            [codes::FALCO_RHS_FIELD]
        );
        assert_eq!(
            codes("proc.name regex bash", "syscall"),
            [codes::FALCO_REGEX_SIMPLE]
        );
        assert_eq!(
            codes("proc.name = proc.pname", "syscall"),
            [codes::FALCO_FIELD_AS_VALUE]
        );
        assert_eq!(
            codes("evt.dir = <", "syscall"),
            [codes::FALCO_DEPRECATED_FIELD]
        );
        assert!(codes("join(\",\", (proc.name, proc.pname)) = a", "syscall").is_empty());
        assert_eq!(
            codes("join(proc.name, proc.pname) = a", "syscall"),
            [codes::FALCO_TRANSFORMER]
        );
        assert_eq!(
            codes("proc.nmae = a", "syscall"),
            [codes::FALCO_UNKNOWN_FIELD]
        );
    }
}
