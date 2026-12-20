//! Splunk search macros as validation reads them (splunk-macros-1.0,
//! `splunk.macros::1.0`, RFC 0033, opentidehq/opentide#3554): the backtick
//! calls of a search ([`calls`]), their resolution per tenant through the
//! workspace's `[[macros]]` of `platforms/splunk.toml`, the tenant's snapshot
//! and the bundled catalogue ([`resolve`]), and the search with its calls
//! expanded ([`expand`]), which the SPL engine then checks again.
//!
//! I/O-free: `opentide-workspace` reads the file and the snapshots into a
//! [`MacroWorkspace`], and `opentide-analysis` runs the SPL engine over what
//! [`expand`] writes.

use std::collections::BTreeMap;
use std::ops::Range;
use std::sync::Arc;

#[cfg(verus_keep_ghost)]
use opentide_spec::lemma_ascii_char;
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;
#[cfg(verus_keep_ghost)]
use vstd::utf8::{encode_utf8, is_char_boundary, valid_utf8};

#[cfg(verus_keep_ghost)]
use crate::datasets::occurs_at;

use crate::Severity;

/// How deep an expansion may nest: a call nested deeper is
/// `splunk_macro_depth`.
pub const DEPTH_LIMIT: usize = 16;

/// How many calls the expansion of one search may expand, counting those a
/// stop undoes: past it, the outermost call being expanded stops with
/// `splunk_macro_depth`. Keeps a fan-out (each macro calling the next many
/// times) from growing exponentially within [`DEPTH_LIMIT`].
pub const CALL_LIMIT: usize = 10_000;

/// How many bytes the expansion of one search may add to it: past it, the
/// outermost call being expanded stops with `splunk_macro_depth`.
pub const SIZE_LIMIT: usize = 1 << 20;

/// The text an `iseval` macro's call stands for in an expansion, before its
/// name: its result is computed by Splunk and unknown offline.
pub const ISEVAL_PLACEHOLDER: &str = "opentide_iseval_";

/// The token a definition's `$arg$` is replaced by for its standalone check.
pub const NEUTRAL_ARGUMENT: &str = "opentide_arg";

/// A macro's sharing: who can call it.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Default)]
pub enum Sharing {
    /// Visible in its own app.
    #[default]
    App,
    /// Visible in every app.
    Global,
}

impl Sharing {
    /// Splunk's word for it.
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::App => "app",
            Self::Global => "global",
        }
    }

    /// The sharing Splunk's word names: `app` or `global`; `None` for any
    /// other (`user`, private).
    #[must_use]
    pub fn parse(text: &str) -> Option<Self> {
        match text {
            "app" => Some(Self::App),
            "global" => Some(Self::Global),
            _ => None,
        }
    }
}

/// Where a macro a call resolves to is defined.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Origin {
    /// An enabled `[[macros]]` entry of `platforms/splunk.toml`, by its
    /// index among the file's entries (all of them, disabled ones included).
    File(usize),
    /// The tenant's committed snapshot.
    Snapshot,
}

/// One macro: an entry of the file, or a stanza of a tenant's snapshot.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Macro {
    /// The name, without the argument count.
    pub name: String,
    /// The argument names, in call order: their number is the arity.
    pub args: Vec<String>,
    /// What a call expands to; `$arg$` stands for an argument.
    pub definition: String,
    /// The definition is an eval expression.
    pub iseval: bool,
    /// The eval expression that validates a call's arguments.
    pub validation: String,
    /// Why it exists.
    pub description: String,
    /// The app it lives in; `None` for a file entry without `app`, which is
    /// in each of its tenants' own app.
    pub app: Option<String>,
    /// App or global.
    pub sharing: Sharing,
    /// The tenants a file entry is defined on; empty for a snapshot's.
    pub tenants: Vec<String>,
    /// Where it is defined.
    pub origin: Origin,
}

impl Macro {
    /// The number of arguments it takes.
    #[must_use]
    pub fn arity(&self) -> usize {
        self.args.len()
    }

    /// Splunk's stanza name: `name`, or `name(n)` for `n` arguments.
    #[must_use]
    pub fn stanza(&self) -> String {
        stanza(&self.name, self.arity())
    }

    /// The app it is in on a tenant whose own app is `tenant_app`.
    #[must_use]
    pub fn app_on<'a>(&'a self, tenant_app: &'a str) -> &'a str {
        self.app.as_deref().unwrap_or(tenant_app)
    }

    /// Whether it is defined on `tenant` (a file entry naming it).
    #[must_use]
    pub fn deploys_to(&self, tenant: &str) -> bool {
        self.tenants.iter().any(|named| named == tenant)
    }

    /// Its signature as a call writes it: `name` or `name(a, b)`.
    #[must_use]
    pub fn signature(&self) -> String {
        if self.args.is_empty() {
            self.name.clone()
        } else {
            format!("{}({})", self.name, self.args.join(", "))
        }
    }
}

/// Splunk's stanza name for `name` with `arity` arguments.
#[must_use]
pub fn stanza(name: &str, arity: usize) -> String {
    if arity == 0 {
        name.to_owned()
    } else {
        format!("{name}({arity})")
    }
}

/// A Splunk tenant of `platforms/splunk.toml`: its name and the app its
/// saved searches run in (`setup.app`, as written: a placeholder stays one).
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct Tenant {
    /// The tenant's name.
    pub name: String,
    /// Its `setup.app`.
    pub app: String,
}

/// What a Splunk rule's calls resolve against: the file's enabled entries,
/// the configured Splunk tenants, and the tenants' committed snapshots.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct MacroWorkspace {
    /// The enabled `[[macros]]` entries of `platforms/splunk.toml`, in file
    /// order.
    pub macros: Arc<[Macro]>,
    /// The Splunk tenants the configuration names, in its order.
    pub tenants: Vec<Tenant>,
    /// Each tenant with a committed snapshot, with its enabled, shared
    /// stanzas (sorted by app, then stanza).
    pub snapshots: BTreeMap<String, Arc<[Macro]>>,
    /// The file the entries are in, relative to the workspace.
    pub path: String,
}

impl MacroWorkspace {
    /// Whether there is anything to resolve a call against but the bundled
    /// catalogue: an entry of the file, or a tenant's snapshot.
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.macros.is_empty() && self.snapshots.is_empty()
    }

    /// The configured tenant called `name`.
    #[must_use]
    pub fn tenant(&self, name: &str) -> Option<&Tenant> {
        self.tenants.iter().find(|tenant| tenant.name == name)
    }

    /// The tenants a rule deploys to: those its block's `tenants` names
    /// (`named`) that the configuration has, else every configured one.
    #[must_use]
    pub fn rule_tenants(&self, named: Option<&[String]>) -> Vec<&Tenant> {
        match named {
            Some(named) if !named.is_empty() => self
                .tenants
                .iter()
                .filter(|tenant| named.contains(&tenant.name))
                .collect(),
            _ => self.tenants.iter().collect(),
        }
    }
}

// ------------------------------------------------------------------ calls

/// One backtick call of a search.
#[verus_verify]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Call {
    /// Its bytes, both backticks included.
    pub span: Range<usize>,
    /// The macro's name.
    pub name: String,
    /// The bytes of the name.
    pub name_span: Range<usize>,
    /// The arguments, each trimmed, in order.
    pub args: Vec<String>,
}

#[verus_verify]
impl Call {
    /// The number of arguments.
    #[must_use]
    #[verus_spec(r => ensures r == self.args@.len())]
    pub fn arity(&self) -> usize {
        self.args.len()
    }
}

/// What a backtick of a search starts.
#[verus_verify]
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Scanned {
    /// A well-formed call.
    Call(Call),
    /// Text between backticks that is no call (`splunk_macro_call`), or a
    /// backtick that is never closed.
    Malformed {
        /// Its bytes.
        span: Range<usize>,
        /// What is wrong.
        message: String,
    },
}

#[verus_verify]
impl Scanned {
    /// Its bytes.
    #[must_use]
    #[verus_spec(r => ensures r.start == scan_start(*self), r.end == scan_end(*self))]
    pub fn span(&self) -> Range<usize> {
        match self {
            Self::Call(call) => Range {
                start: call.span.start,
                end: call.span.end,
            },
            Self::Malformed { span, .. } => Range {
                start: span.start,
                end: span.end,
            },
        }
    }
}

/// The calls of `text`, in order: text between two backticks, outside a
/// double-quoted value and a comment (three backticks), where a backslash
/// escapes the next character.
///
/// Proved (`scans_ok`): every scan starts on a backtick, is non-empty and
/// ends inside the text, both ends on char boundaries, and each starts at or
/// after the end of the one before; a call ends on a backtick too and its
/// name lies between its backticks.
#[must_use]
#[verus_spec(out =>
    ensures
        scans_ok(text.spec_bytes(), out@),
)]
pub fn calls(text: &str) -> Vec<Scanned> {
    let bytes = text.as_bytes();
    proof! { vstd::utf8::encode_utf8_valid_utf8(text@); }
    let mut out: Vec<Scanned> = Vec::new();
    let mut quoted = false;
    let mut at = 0;
    let tick = [b'`'];
    proof! { assert(tick@ =~= seq![96u8]); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            at <= bytes@.len(),
            tick@ == seq![96u8],
            valid_utf8(bytes@),
            bytes@ == text.spec_bytes(),
            scans_ok(bytes@, out@),
            ends_by(out@, at as int),
        decreases bytes@.len() - at,
    ))]
    while at < bytes.len() {
        let byte = bytes[at];
        if byte == b'\\' {
            // Two bytes on, or to the end.
            at = if bytes.len() - at > 1 {
                at + 2
            } else {
                bytes.len()
            };
        } else if byte == b'"' {
            quoted = !quoted;
            at += 1;
        } else if byte == b'`' && !quoted {
            if bytes.len() - at > 2 && bytes[at + 1] == b'`' && bytes[at + 2] == b'`' {
                // A comment, to the next three backticks (or the end).
                let ticks = [b'`', b'`', b'`'];
                at = match find_from(bytes, at + 3, ticks.as_slice()) {
                    Some(end) => end + 3,
                    None => bytes.len(),
                };
            } else if let Some(close) = closing_backtick(bytes, at + 1) {
                proof! { lemma_backticks(bytes@, at as int, close as int); }
                out.push(call_at(text, at, close));
                at = close + 1;
            } else if let Some(close) = find_from(bytes, at + 1, tick.as_slice()) {
                // A quote in the call that is never closed hides its closing
                // backtick.
                proof! {
                    assert(bytes@.subrange(close as int, close + 1)[0] == bytes@[close as int]);
                    lemma_backticks(bytes@, at as int, close as int);
                }
                out.push(Scanned::Malformed {
                    span: Range {
                        start: at,
                        end: close + 1,
                    },
                    message: "the call's quotes are not balanced".to_owned(),
                });
                at = close + 1;
            } else {
                proof! {
                    vstd::utf8::is_char_boundary_start_end_of_seq(bytes@);
                    lemma_ascii_char(bytes@, at as int);
                }
                out.push(Scanned::Malformed {
                    span: Range {
                        start: at,
                        end: bytes.len(),
                    },
                    message: "this backtick is never closed".to_owned(),
                });
                at = bytes.len();
            }
        } else {
            at += 1;
        }
    }
    out
}

/// The first occurrence of `needle` in `bytes` at or after `from`: the
/// trusted memchr search (`datasets::find`) over the rest.
#[verus_spec(r =>
    requires
        from <= bytes@.len(),
    ensures
        r is Some ==> from <= r->Some_0 && occurs_at(bytes@, needle@, r->Some_0 as int),
)]
fn find_from(bytes: &[u8], from: usize, needle: &[u8]) -> Option<usize> {
    let rest = vstd::slice::slice_subrange(bytes, from, bytes.len());
    match crate::datasets::find(rest, needle) {
        Some(k) => {
            proof! {
                assert(rest@ == bytes@.subrange(from as int, bytes@.len() as int));
                assert(bytes@.subrange(from + k, from + k + needle@.len()) =~= rest@.subrange(k as int, k + needle@.len()));
            }
            Some(from + k)
        }
        None => None,
    }
}

/// The backtick that closes a call whose content starts at `from`: the next
/// one outside a double-quoted argument, a backslash escaping the next byte.
#[verus_spec(r =>
    requires
        from <= bytes@.len(),
    ensures
        r is Some ==> from <= r->Some_0 < bytes@.len() && bytes@[r->Some_0 as int] == 96u8,
)]
fn closing_backtick(bytes: &[u8], from: usize) -> Option<usize> {
    let mut quoted = false;
    let mut at = from;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            from <= at <= bytes@.len(),
        decreases bytes@.len() - at,
    ))]
    while at < bytes.len() {
        let byte = bytes[at];
        if byte == b'\\' {
            // Two bytes on, or to the end.
            at = if bytes.len() - at > 1 {
                at + 2
            } else {
                bytes.len()
            };
        } else if byte == b'"' {
            quoted = !quoted;
            at += 1;
        } else if byte == b'`' && !quoted {
            return Some(at);
        } else {
            at += 1;
        }
    }
    None
}

/// What [`read_call`] finds in the text between a call's backticks.
#[verus_verify]
struct Read {
    /// The white space before the name, in bytes.
    lead: usize,
    /// The macro's name.
    name: String,
    /// The arguments, each trimmed.
    args: Vec<String>,
}

/// The name and arguments of the call whose backticks hold `inner`, or what
/// is wrong with it. Trusted (docs/internal/proofs.md): the trimming, the
/// name's end and the argument split read characters, which Verus has no
/// reading of. Its one claim is that the name lies in `inner`, after `lead`
/// bytes.
#[verus_verify(external_body)]
#[verus_spec(r =>
    ensures
        r is Ok ==> r->Ok_0.lead + vstd::utf8::encode_utf8(r->Ok_0.name@).len()
            <= inner.spec_bytes().len(),
)]
fn read_call(inner: &str) -> Result<Read, &'static str> {
    let lead = inner.len() - inner.trim_start().len();
    let content = inner.trim();
    if content.is_empty() {
        return Err("an empty call names no macro");
    }
    let name_end = content
        .find(|c: char| c == '(' || c.is_whitespace() || c == '"')
        .unwrap_or(content.len());
    let name = content.get(..name_end).unwrap_or_default();
    if name.is_empty() {
        return Err("a call starts with the macro's name");
    }
    let rest = content.get(name_end..).unwrap_or_default();
    let args = if rest.is_empty() {
        Vec::new()
    } else {
        let Some(list) = rest.strip_prefix('(').and_then(|r| r.strip_suffix(')')) else {
            if rest.starts_with('(') && !rest.ends_with(')') {
                return Err("the call's parentheses are not balanced");
            }
            return Err("a call is `name` or `name(arguments)`");
        };
        split_arguments(list)?
    };
    Ok(Read {
        lead,
        name: name.to_owned(),
        args,
    })
}

/// The call between the backticks at `open` and `close`.
#[verus_spec(r =>
    requires
        open < close < text.len(),
        text.spec_bytes()[open as int] == 96u8,
        text.spec_bytes()[close as int] == 96u8,
    ensures
        scan_start(r) == open,
        scan_end(r) == close + 1,
        scan_ok(text.spec_bytes(), r),
)]
fn call_at(text: &str, open: usize, close: usize) -> Scanned {
    proof! {
        vstd::utf8::encode_utf8_valid_utf8(text@);
        lemma_backticks(text.spec_bytes(), open as int, close as int);
    }
    let inner = crate::text::cut(text, open + 1, close);
    let span = Range {
        start: open,
        end: close + 1,
    };
    match read_call(inner) {
        Err(message) => Scanned::Malformed {
            span,
            message: message.to_owned(),
        },
        Ok(read) => {
            let name_start = open + 1 + read.lead;
            let name_end = name_start + read.name.as_str().len();
            Scanned::Call(Call {
                span,
                name_span: Range {
                    start: name_start,
                    end: name_end,
                },
                name: read.name,
                args: read.args,
            })
        }
    }
}

/// The arguments of `list`, the text between a call's parentheses, split at
/// the commas outside double quotes and nested parentheses, each trimmed.
fn split_arguments(list: &str) -> Result<Vec<String>, &'static str> {
    let bytes = list.as_bytes();
    let mut args = Vec::new();
    let mut depth = 0usize;
    let mut quoted = false;
    let mut start = 0;
    let mut at = 0;
    while at < bytes.len() {
        match bytes[at] {
            b'\\' => at += 1,
            b'"' => quoted = !quoted,
            b'(' if !quoted => depth += 1,
            b')' if !quoted => {
                depth = depth
                    .checked_sub(1)
                    .ok_or("the call's parentheses are not balanced")?;
            }
            b',' if !quoted && depth == 0 => {
                args.push(list.get(start..at).unwrap_or_default().trim().to_owned());
                start = at + 1;
            }
            _ => {}
        }
        at += 1;
    }
    if quoted {
        return Err("the call's quotes are not balanced");
    }
    if depth != 0 {
        return Err("the call's parentheses are not balanced");
    }
    args.push(list.get(start..).unwrap_or_default().trim().to_owned());
    if args.iter().any(String::is_empty) {
        return Err("a call's argument is empty");
    }
    Ok(args)
}

// ------------------------------------------------------------- resolution

/// The bundled catalogue's arities for a name (`data/catalogs/spl/macros.toml`):
/// empty when it does not know the name.
pub type Catalogue<'a> = &'a dyn Fn(&str) -> Vec<usize>;

/// What a call resolves to on a tenant.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Found<'a> {
    /// A macro of the file or of the tenant's snapshot.
    Macro(&'a Macro),
    /// Only the bundled catalogue knows it: the call is not expanded.
    Catalogue,
}

/// Why a call does not resolve on a tenant.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Unresolved {
    /// `splunk_macro_not_visible`, `_not_deployed`, `_arity` or `_unknown`.
    pub code: &'static str,
    /// Error or warning.
    pub severity: Severity,
    /// What is wrong, naming the tenant.
    pub message: String,
}

/// Whether `m` is the macro (name, arity) a search in `app` sees: of that
/// app, or global.
fn visible(m: &Macro, tenant_app: &str, app: &str) -> bool {
    m.sharing == Sharing::Global || m.app_on(tenant_app) == app
}

/// The macro of (name, arity) among `macros` that a search in `tenant`'s app
/// sees: the app's own, else a global one, from the app first in ASCII
/// order.
fn pick<'a>(
    macros: impl Iterator<Item = &'a Macro> + Clone,
    tenant: &Tenant,
    name: &str,
    arity: usize,
) -> Option<&'a Macro> {
    let same = move |m: &&'a Macro| m.name == name && m.arity() == arity;
    macros
        .clone()
        .filter(same)
        .find(|m| m.app_on(&tenant.app) == tenant.app)
        .or_else(|| {
            macros
                .filter(same)
                .filter(|m| m.sharing == Sharing::Global)
                .min_by(|a, b| a.app_on(&tenant.app).cmp(b.app_on(&tenant.app)))
        })
}

/// The call (name, arity) on `tenant`, in the tenant's app: the file's
/// enabled entries for the tenant, then its snapshot, then (only for a
/// tenant without a snapshot) the bundled catalogue (splunk-macros-1.0,
/// Resolution).
///
/// # Errors
///
/// The first of `splunk_macro_not_visible`, `splunk_macro_not_deployed`,
/// `splunk_macro_arity` and `splunk_macro_unknown` that applies.
pub fn resolve<'a>(
    workspace: &'a MacroWorkspace,
    tenant: &Tenant,
    name: &str,
    arity: usize,
    catalogue: Catalogue<'_>,
) -> Result<Found<'a>, Unresolved> {
    let file = workspace
        .macros
        .iter()
        .filter(|m| m.deploys_to(&tenant.name));
    if let Some(found) = pick(file.clone(), tenant, name, arity) {
        return Ok(Found::Macro(found));
    }
    let snapshot = workspace.snapshots.get(&tenant.name);
    let held = snapshot.map(|s| s.iter()).into_iter().flatten();
    if let Some(found) = pick(held.clone(), tenant, name, arity) {
        return Ok(Found::Macro(found));
    }
    let known = if snapshot.is_none() {
        catalogue(name)
    } else {
        Vec::new()
    };
    if known.contains(&arity) {
        return Ok(Found::Catalogue);
    }
    let shown = stanza(name, arity);
    let on = &tenant.name;
    let same = |m: &&Macro| m.name == name && m.arity() == arity;
    if file.clone().chain(held.clone()).any(|m| same(&m)) {
        return Err(Unresolved {
            code: crate::codes::SPLUNK_MACRO_NOT_VISIBLE,
            severity: Severity::Error,
            message: format!(
                "`{shown}` is shared only in another app on tenant '{on}': a search in app '{}' cannot see it",
                tenant.app
            ),
        });
    }
    if workspace.macros.iter().any(|m| same(&m)) {
        return Err(Unresolved {
            code: crate::codes::SPLUNK_MACRO_NOT_DEPLOYED,
            severity: Severity::Error,
            message: format!(
                "`{shown}` is a macro that `platforms/splunk.toml` defines for other tenants, not for tenant '{on}'"
            ),
        });
    }
    let mut seen: Vec<usize> = file
        .chain(held)
        .filter(|m| m.name == name && visible(m, &tenant.app, &tenant.app))
        .map(Macro::arity)
        .collect();
    let only_catalogue = seen.is_empty() && !known.is_empty();
    seen.extend(known);
    seen.sort_unstable();
    seen.dedup();
    if !seen.is_empty() {
        let takes = seen
            .iter()
            .map(|n| n.to_string())
            .collect::<Vec<_>>()
            .join(" or ");
        return Err(Unresolved {
            code: crate::codes::SPLUNK_MACRO_ARITY,
            severity: if only_catalogue {
                Severity::Warning
            } else {
                Severity::Error
            },
            message: format!(
                "`{name}` takes {takes} argument(s) on tenant '{on}', not {arity}: `{shown}` is not defined there"
            ),
        });
    }
    let (severity, why) = if snapshot.is_some() {
        (
            Severity::Error,
            "neither the file nor its snapshot defines it",
        )
    } else {
        (
            Severity::Warning,
            "the file does not define it and the tenant has no snapshot (`opentide sync splunk`)",
        )
    };
    Err(Unresolved {
        code: crate::codes::SPLUNK_MACRO_UNKNOWN,
        severity,
        message: format!("`{shown}` is not a known macro on tenant '{on}': {why}"),
    })
}

// ---------------------------------------------------------------- expansion

/// `definition` with each `$arg$` that names one of `names` replaced by the
/// value in that position of `values`, as text; a `$word$` that names no
/// argument stays as written.
///
/// Proved: the bytes are `sub`, the plain reference. Left to right, a `$`
/// opens a word that ends at the next `$`; a word that is the first of
/// `names` to read so, with a value in that position, is replaced by the
/// value and reading goes on after the closing `$`; any other `$` is kept and
/// reading goes on right after it, so `$x$y$` reads `$y$` when `x` names no
/// argument. Every other byte is copied. No panic, no overflow.
#[must_use]
#[verus_spec(out =>
    ensures
        encode_utf8(out@) == sub(
            encode_utf8(definition@),
            strings_bytes(names@),
            strings_bytes(values@),
        ),
)]
pub fn substitute(definition: &str, names: &[String], values: &[String]) -> String {
    match substitute_to(definition, names, values, usize::MAX) {
        Some(text) => text,
        None => {
            // `substitute_to` gives up only on a text longer than the cap,
            // which no text of `usize` bytes is.
            proof! { assert(false); }
            String::new()
        }
    }
}

/// [`substitute`], given up on (`None`) as soon as the text written passes
/// `cap` bytes: `sub` is then longer than `cap`. The text is built a piece at
/// a time, so it is at most one piece (a value, or a stretch of the
/// definition) past `cap` when the search stops; nothing larger is built.
#[verus_spec(out =>
    ensures
        match out {
            Some(text) => {
                &&& encode_utf8(text@) == sub(
                    encode_utf8(definition@),
                    strings_bytes(names@),
                    strings_bytes(values@),
                )
                &&& encode_utf8(text@).len() <= cap
            },
            None => {
                &&& cap < usize::MAX
                &&& sub(
                    encode_utf8(definition@),
                    strings_bytes(names@),
                    strings_bytes(values@),
                ).len() > cap
            },
        },
)]
fn substitute_to(
    definition: &str,
    names: &[String],
    values: &[String],
    cap: usize,
) -> Option<String> {
    let bytes = definition.as_bytes();
    proof_decl! {
        let ghost nb = strings_bytes(names@);
        let ghost vb = strings_bytes(values@);
    }
    proof! {
        vstd::utf8::encode_utf8_valid_utf8(definition@);
        vstd::utf8::is_char_boundary_start_end_of_seq(bytes@);
        assert(bytes@ == encode_utf8(definition@));
        assert(bytes@.skip(0) =~= bytes@);
    }
    let mut out = crate::std_specs::string_with_capacity(if definition.len() < cap {
        definition.len()
    } else {
        cap
    });
    let mut pos = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            pos <= bytes@.len(),
            valid_utf8(bytes@),
            bytes@ == definition.spec_bytes(),
            is_char_boundary(bytes@, pos as int),
            is_char_boundary(bytes@, bytes@.len() as int),
            nb == strings_bytes(names@),
            vb == strings_bytes(values@),
            encode_utf8(out@).len() <= cap,
            encode_utf8(out@) + sub(bytes@.skip(pos as int), nb, vb) == sub(bytes@, nb, vb),
        decreases bytes@.len() - pos,
    ))]
    while pos < bytes.len() {
        proof_decl! { let ghost out0 = out@; }
        match find_dollar(bytes, pos) {
            None => {
                // No `$` is left: the rest is copied.
                proof! { lemma_step_tail(bytes@, pos as int, nb, vb); }
                push_cut(&mut out, definition, pos, bytes.len());
                proof! {
                    assert(bytes@.skip(bytes@.len() as int) =~= Seq::<u8>::empty());
                    assert(bytes@.subrange(pos as int, bytes@.len() as int) =~= bytes@.skip(pos as int));
                    assert(encode_utf8(out@) + sub(bytes@.skip(bytes@.len() as int), nb, vb) =~= encode_utf8(out0) + sub(bytes@.skip(pos as int), nb, vb));
                }
                pos = bytes.len();
            }
            Some(open) => {
                proof! {
                    lemma_ascii_char(bytes@, open as int);
                    lemma_step_plain(bytes@, pos as int, open as int, nb, vb);
                }
                push_cut(&mut out, definition, pos, open);
                proof_decl! { let ghost out1 = out@; }
                if byte_len(&out) > cap {
                    proof! {
                        assert(encode_utf8(out1) == encode_utf8(out0) + bytes@.subrange(pos as int, open as int));
                        assert(sub(bytes@, nb, vb).len() >= encode_utf8(out1).len() + 0);
                    }
                    return None;
                }
                match reference_at(bytes, open, names, values.len()) {
                    Some((k, next)) => {
                        proof! {
                            lemma_ascii_char(bytes@, next as int - 1);
                            lemma_step_ref(bytes@, open as int, next as int, k as int, nb, vb);
                            vstd::utf8::encode_utf8_concat(out@, values@[k as int]@);
                            assert(vb[k as int] == encode_utf8(values@[k as int]@));
                        }
                        out.push_str(values[k].as_str());
                        proof! {
                            assert(encode_utf8(out1) == encode_utf8(out0) + bytes@.subrange(pos as int, open as int));
                            assert(encode_utf8(out@) + sub(bytes@.skip(next as int), nb, vb) =~= encode_utf8(out0) + sub(bytes@.skip(pos as int), nb, vb));
                        }
                        pos = next;
                    }
                    None => {
                        proof! { lemma_step_keep(bytes@, open as int, nb, vb); }
                        push_cut(&mut out, definition, open, open + 1);
                        proof! {
                            assert(bytes@.subrange(open as int, open as int + 1) =~= seq![36u8]);
                            assert(encode_utf8(out1) == encode_utf8(out0) + bytes@.subrange(pos as int, open as int));
                            assert(encode_utf8(out@) + sub(bytes@.skip(open as int + 1), nb, vb) =~= encode_utf8(out0) + sub(bytes@.skip(pos as int), nb, vb));
                        }
                        pos = open + 1;
                    }
                }
            }
        }
        if byte_len(&out) > cap {
            return None;
        }
    }
    proof! { assert(bytes@.skip(pos as int) =~= Seq::<u8>::empty()); }
    Some(out)
}

/// The bytes of `text`, counted from its slice: `str::len` of a text is a
/// cast Verus cannot bound, the slice's length is exact.
#[verus_spec(r => ensures r == encode_utf8(text@).len())]
fn byte_len(text: &String) -> usize {
    text.as_str().as_bytes().len()
}

/// Appends `definition[start..end]` to `out`.
#[verus_spec(
    requires
        start <= end,
        is_char_boundary(definition.spec_bytes(), start as int),
        is_char_boundary(definition.spec_bytes(), end as int),
    ensures
        encode_utf8(final(out)@) == encode_utf8(old(out)@)
            + definition.spec_bytes().subrange(start as int, end as int),
)]
fn push_cut(out: &mut String, definition: &str, start: usize, end: usize) {
    let piece = crate::text::cut(definition, start, end);
    proof! { vstd::utf8::encode_utf8_concat(out@, piece@); }
    out.push_str(piece);
}

/// The first `$` of `bytes` at or after `from`.
#[verus_spec(r =>
    requires
        from <= bytes@.len(),
    ensures
        match r {
            Some(p) => {
                &&& from <= p < bytes@.len()
                &&& bytes@[p as int] == 36u8
                &&& forall|j: int| from <= j < p ==> bytes@[j] != 36u8
            },
            None => forall|j: int| from <= j < bytes@.len() ==> bytes@[j] != 36u8,
        },
)]
fn find_dollar(bytes: &[u8], from: usize) -> Option<usize> {
    let mut at = from;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            from <= at <= bytes@.len(),
            forall|j: int| from <= j < at ==> bytes@[j] != 36u8,
        decreases bytes@.len() - at,
    ))]
    while at < bytes.len() {
        if bytes[at] == b'$' {
            return Some(at);
        }
        at += 1;
    }
    None
}

/// The first of `names` that reads as `bytes[a..b]`.
#[verus_spec(r =>
    requires
        a <= b <= bytes@.len(),
    ensures
        match r {
            Some(k) => {
                &&& k < names@.len()
                &&& index_of(strings_bytes(names@), bytes@.subrange(a as int, b as int))
                    == Some(k as int)
            },
            None => index_of(strings_bytes(names@), bytes@.subrange(a as int, b as int)) is None,
        },
)]
fn word_index(names: &[String], bytes: &[u8], a: usize, b: usize) -> Option<usize> {
    let word = vstd::slice::slice_subrange(bytes, a, b);
    proof_decl! { let ghost nb = strings_bytes(names@); }
    let mut k = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            k <= names@.len(),
            nb == strings_bytes(names@),
            word@ == bytes@.subrange(a as int, b as int),
            forall|i: int| 0 <= i < k ==> nb[i] != word@,
        decreases names@.len() - k,
    ))]
    while k < names.len() {
        let name = names[k].as_str().as_bytes();
        proof! {
            assert(name@ == nb[k as int]);
        }
        if name.len() == word.len() && crate::mask::matches_here(word, name, 0) {
            proof! {
                assert(word@.subrange(0, name@.len() as int) =~= word@);
                lemma_index_of(nb, word@, k as int);
            }
            return Some(k);
        }
        proof! {
            if name@.len() == word@.len() {
                assert(word@.subrange(0, name@.len() as int) =~= word@);
            }
        }
        k += 1;
    }
    proof! { lemma_no_index(nb, word@); }
    None
}

/// What a `$` at `open` reads as: the index of the argument it names and the
/// end of the reference, when it is one (`replaced`).
#[verus_spec(r =>
    requires
        open < bytes.len(),
        bytes@[open as int] == 36u8,
    ensures
        match r {
            Some((k, next)) => {
                &&& k < values_len
                &&& open < next <= bytes@.len()
                &&& bytes@[next - 1] == 36u8
                &&& replaced(bytes@.skip(open as int), strings_bytes(names@), values_len as int)
                    == Some((k as int, (next - open) as int))
            },
            None => replaced(bytes@.skip(open as int), strings_bytes(names@), values_len as int)
                is None,
        },
)]
fn reference_at(
    bytes: &[u8],
    open: usize,
    names: &[String],
    values_len: usize,
) -> Option<(usize, usize)> {
    let Some(close) = find_dollar(bytes, open + 1) else {
        proof! {
            let after = bytes@.skip(open as int).skip(1);
            assert forall|i: int| 0 <= i < after.len() implies after[i] != 36u8 by {
                assert(after[i] == bytes@[open as int + 1 + i]);
            }
            lemma_no_dollar(after);
        }
        return None;
    };
    let word = word_index(names, bytes, open + 1, close);
    proof! {
        let after = bytes@.skip(open as int).skip(1);
        let j = close as int - open as int - 1;
        assert forall|i: int| 0 <= i < j implies after[i] != 36u8 by {
            assert(after[i] == bytes@[open as int + 1 + i]);
        }
        assert(after[j] == bytes@[close as int]);
        lemma_dollar_at(after, j);
        assert(after.take(j) =~= bytes@.subrange(open as int + 1, close as int));
    }
    match word {
        Some(k) if k < values_len => Some((k, close + 1)),
        _ => None,
    }
}

/// A part of an expanded search that a call wrote.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Piece {
    /// Its bytes in [`Expanded::text`].
    pub range: Range<usize>,
    /// The outermost call in the search it comes from.
    pub call: Range<usize>,
    /// The macros expanded down to it, outermost first, as stanzas.
    pub chain: Vec<String>,
}

/// A finding at a call of the search, from its resolution or expansion.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CallFinding {
    /// The outermost call it is at, in the search.
    pub span: Range<usize>,
    /// The code.
    pub code: &'static str,
    /// Error or warning.
    pub severity: Severity,
    /// What is wrong.
    pub message: String,
}

/// A search with its calls expanded on one tenant ([`expand`]).
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct Expanded {
    /// The expanded search.
    pub text: String,
    /// What each expanded call wrote, every level of nesting, in the order
    /// they were written (an outer piece before the pieces inside it).
    pub pieces: Vec<Piece>,
    /// What the resolution found at the calls.
    pub findings: Vec<CallFinding>,
}

impl Expanded {
    /// The innermost piece that holds the byte `at` of [`Self::text`].
    #[must_use]
    pub fn piece_at(&self, at: usize) -> Option<&Piece> {
        self.pieces
            .iter()
            .filter(|piece| piece.range.contains(&at))
            .min_by_key(|piece| piece.range.len())
    }

    /// The outermost pieces, in order.
    pub fn outermost(&self) -> impl Iterator<Item = &Piece> {
        self.pieces.iter().filter(|piece| piece.chain.len() == 1)
    }

    /// The offset of the search that the byte `at` of [`Self::text`] comes
    /// from, outside every piece (inside one, the call's start).
    #[must_use]
    pub fn source_offset(&self, at: usize) -> usize {
        let mut shift: isize = 0;
        for piece in self.outermost() {
            if at < piece.range.start {
                break;
            }
            if at < piece.range.end {
                return piece.call.start;
            }
            shift += piece.range.len().cast_signed() - piece.call.len().cast_signed();
        }
        at.cast_signed()
            .saturating_sub(shift)
            .max(0)
            .cast_unsigned()
    }
}

/// The identity of a macro being expanded: (name, arity, app).
type Identity = (String, usize, String);

struct Expander<'a> {
    workspace: &'a MacroWorkspace,
    tenant: &'a Tenant,
    catalogue: Catalogue<'a>,
    /// The search's own length: [`SIZE_LIMIT`] counts what is added to it.
    search: usize,
    /// The calls expanded so far in the search, those undone by a stop too:
    /// [`CALL_LIMIT`] bounds the work, not only what is kept.
    spent: std::cell::Cell<usize>,
}

/// Why an outermost call is not expanded at all.
struct Stop {
    code: &'static str,
    message: String,
}

impl Expander<'_> {
    /// A call to a macro already being expanded is a cycle; one nested
    /// deeper than [`DEPTH_LIMIT`], or one past the search's budget
    /// ([`CALL_LIMIT`], [`SIZE_LIMIT`]), stops the expansion too.
    fn guard(
        &self,
        out: &Expanded,
        stack: &[Identity],
        chain: &[String],
        identity: &Identity,
        stanza: &str,
    ) -> Result<(), Stop> {
        if stack.contains(identity) {
            let mut path = chain.to_vec();
            path.push(stanza.to_owned());
            return Err(Stop {
                code: crate::codes::SPLUNK_MACRO_CYCLE,
                message: format!(
                    "the expansion of `{}` on tenant '{}' calls `{stanza}` again, which is being expanded",
                    path.join("` → `"),
                    self.tenant.name,
                ),
            });
        }
        if stack.len() >= DEPTH_LIMIT {
            return Err(Stop {
                code: crate::codes::SPLUNK_MACRO_DEPTH,
                message: format!(
                    "the expansion of `{}` on tenant '{}' nests deeper than {DEPTH_LIMIT} macros",
                    chain.first().map_or(stanza, String::as_str),
                    self.tenant.name
                ),
            });
        }
        let added = out.text.len().saturating_sub(self.search);
        if self.spent.get() >= CALL_LIMIT || added >= SIZE_LIMIT {
            return Err(Stop {
                code: crate::codes::SPLUNK_MACRO_DEPTH,
                message: format!(
                    "the expansion of `{}` on tenant '{}' grows past {CALL_LIMIT} calls or {SIZE_LIMIT} bytes",
                    chain.first().map_or(stanza, String::as_str),
                    self.tenant.name
                ),
            });
        }
        self.spent.set(self.spent.get() + 1);
        Ok(())
    }

    /// Writes `text` (a search, or a macro's substituted definition at
    /// `depth`) to `out`, its calls expanded. `stack` holds the macros being
    /// expanded, `chain` their stanzas; `outer` is the outermost call, for
    /// pieces and findings.
    fn write(
        &self,
        text: &str,
        out: &mut Expanded,
        stack: &mut Vec<Identity>,
        chain: &mut Vec<String>,
        outer: Option<&Range<usize>>,
    ) -> Result<(), Stop> {
        let mut copied = 0;
        for scanned in calls(text) {
            let span = scanned.span();
            out.text
                .push_str(text.get(copied..span.start).unwrap_or_default());
            copied = span.end;
            let written = text.get(span.clone()).unwrap_or_default();
            let at = outer.cloned().unwrap_or_else(|| span.clone());
            let call = match scanned {
                Scanned::Malformed { message, .. } => {
                    self.note(
                        out,
                        &at,
                        chain,
                        crate::codes::SPLUNK_MACRO_CALL,
                        Severity::Error,
                        &message,
                    );
                    out.text.push_str(written);
                    continue;
                }
                Scanned::Call(call) => call,
            };
            let found = resolve(
                self.workspace,
                self.tenant,
                &call.name,
                call.arity(),
                self.catalogue,
            );
            let m = match found {
                Ok(Found::Macro(m)) => m,
                Ok(Found::Catalogue) => {
                    out.text.push_str(written);
                    continue;
                }
                Err(unresolved) => {
                    self.note(
                        out,
                        &at,
                        chain,
                        unresolved.code,
                        unresolved.severity,
                        &unresolved.message,
                    );
                    out.text.push_str(written);
                    continue;
                }
            };
            let identity: Identity = (
                m.name.clone(),
                m.arity(),
                m.app_on(&self.tenant.app).to_owned(),
            );
            let stanza = m.stanza();
            let mark = (out.text.len(), out.pieces.len(), out.findings.len());
            let mut result = self.guard(out, stack, chain, &identity, &stanza);
            if result.is_ok() {
                chain.push(stanza);
                stack.push(identity);
                result = self.body(m, &call.args, out, stack, chain, &at);
                stack.pop();
                if result.is_ok() {
                    out.pieces.push(Piece {
                        range: mark.0..out.text.len(),
                        call: at.clone(),
                        chain: chain.clone(),
                    });
                }
                chain.pop();
            }
            if let Err(stop) = result {
                if outer.is_some() {
                    return Err(stop);
                }
                // The outermost call stays as written.
                out.text.truncate(mark.0);
                out.pieces.truncate(mark.1);
                out.findings.truncate(mark.2);
                out.findings.push(CallFinding {
                    span: at,
                    code: stop.code,
                    severity: Severity::Error,
                    message: stop.message,
                });
                out.text.push_str(written);
            }
        }
        out.text.push_str(text.get(copied..).unwrap_or_default());
        Ok(())
    }

    /// Writes what a call to `m` with `args` expands to: an `iseval`
    /// macro's placeholder, or its substituted definition with the calls in
    /// it expanded (`m` is on top of `stack` and `chain`).
    fn body(
        &self,
        m: &Macro,
        args: &[String],
        out: &mut Expanded,
        stack: &mut Vec<Identity>,
        chain: &mut Vec<String>,
        at: &Range<usize>,
    ) -> Result<(), Stop> {
        if m.iseval {
            out.text.push('"');
            out.text.push_str(ISEVAL_PLACEHOLDER);
            out.text.push_str(&m.name);
            out.text.push('"');
            return Ok(());
        }
        let body = substitute(&m.definition, &m.args, args);
        self.write(&body, out, stack, chain, Some(at))
    }

    /// A finding at the outermost call `at`; inside an expansion, the
    /// message names the macros it is in.
    fn note(
        &self,
        out: &mut Expanded,
        at: &Range<usize>,
        chain: &[String],
        code: &'static str,
        severity: Severity,
        message: &str,
    ) {
        let message = if chain.is_empty() {
            message.to_owned()
        } else {
            format!("in the expansion of `{}`: {message}", chain.join("` → `"))
        };
        out.findings.push(CallFinding {
            span: at.clone(),
            code,
            severity,
            message,
        });
    }
}

/// `search` with its calls expanded on `tenant` (splunk-macros-1.0,
/// Expansion): a call to a macro of the file or the snapshot is replaced by
/// its definition, its arguments substituted, and the calls in it expanded
/// the same way in the tenant's app; an `iseval` macro's call by
/// `"opentide_iseval_<name>"`; a call the catalogue alone knows, or that
/// does not resolve, stays as written. A cycle, an expansion deeper than
/// [`DEPTH_LIMIT`], or one past the search's budget ([`CALL_LIMIT`] calls,
/// [`SIZE_LIMIT`] bytes) leaves its outermost call as written.
#[must_use]
pub fn expand(
    search: &str,
    workspace: &MacroWorkspace,
    tenant: &Tenant,
    catalogue: Catalogue<'_>,
) -> Expanded {
    let expander = Expander {
        workspace,
        tenant,
        catalogue,
        search: search.len(),
        spent: std::cell::Cell::new(0),
    };
    let mut out = Expanded::default();
    // The outermost level never stops: a stop is caught at its call.
    let _ = expander.write(search, &mut out, &mut Vec::new(), &mut Vec::new(), None);
    out.pieces
        .sort_by_key(|piece| (piece.range.start, piece.chain.len()));
    out
}

/// The calls each definition of `macros` makes, by index: a call resolves
/// for the cycle check by the file's step of the resolution in the entry's
/// own app, on `tenant`. Returns the first cycle met, as the indexes of
/// its macros, from where it closes.
#[must_use]
pub fn file_cycle(macros: &[&Macro], tenant: &Tenant) -> Option<Vec<usize>> {
    let edges: Vec<Vec<usize>> = macros
        .iter()
        .map(|m| {
            let scope = Tenant {
                name: tenant.name.clone(),
                app: m.app_on(&tenant.app).to_owned(),
            };
            calls(&m.definition)
                .into_iter()
                .filter_map(|scanned| match scanned {
                    Scanned::Call(call) => {
                        let found = pick(macros.iter().copied(), &scope, &call.name, call.arity())?;
                        macros.iter().position(|other| std::ptr::eq(*other, found))
                    }
                    Scanned::Malformed { .. } => None,
                })
                .collect()
        })
        .collect();
    let mut state = vec![0u8; macros.len()];
    let mut path = Vec::new();
    for start in 0..macros.len() {
        if let Some(cycle) = walk(start, &edges, &mut state, &mut path) {
            return Some(cycle);
        }
    }
    None
}

fn walk(
    at: usize,
    edges: &[Vec<usize>],
    state: &mut [u8],
    path: &mut Vec<usize>,
) -> Option<Vec<usize>> {
    match state.get(at) {
        Some(1) => {
            let from = path.iter().position(|node| *node == at).unwrap_or(0);
            return Some(path.get(from..).unwrap_or_default().to_vec());
        }
        Some(2) | None => return None,
        _ => {}
    }
    state[at] = 1;
    path.push(at);
    for next in edges.get(at).map(Vec::as_slice).unwrap_or_default() {
        if let Some(cycle) = walk(*next, edges, state, path) {
            return Some(cycle);
        }
    }
    path.pop();
    state[at] = 2;
    None
}

#[cfg(test)]
mod tests;

verus! {

/// The first byte a scan covers.
pub open spec fn scan_start(s: Scanned) -> int {
    match s {
        Scanned::Call(call) => call.span.start as int,
        Scanned::Malformed { span, .. } => span.start as int,
    }
}

/// One past the last byte a scan covers.
pub open spec fn scan_end(s: Scanned) -> int {
    match s {
        Scanned::Call(call) => call.span.end as int,
        Scanned::Malformed { span, .. } => span.end as int,
    }
}

/// A scan lies in `bytes` as `calls` places it: non-empty, inside the text,
/// both ends on char boundaries, starting on a backtick; a call ends on one
/// too and its name lies between them.
pub open spec fn scan_ok(bytes: Seq<u8>, s: Scanned) -> bool {
    &&& 0 <= scan_start(s) < scan_end(s) <= bytes.len()
    &&& is_char_boundary(bytes, scan_start(s))
    &&& is_char_boundary(bytes, scan_end(s))
    &&& bytes[scan_start(s)] == 96u8
    &&& match s {
        Scanned::Call(call) => {
            &&& scan_start(s) + 1 < scan_end(s)
            &&& bytes[scan_end(s) - 1] == 96u8
            &&& scan_start(s) < call.name_span.start <= call.name_span.end <= scan_end(s) - 1
        },
        Scanned::Malformed { .. } => true,
    }
}

/// The scans of `calls`: each well placed, each starting at or after the end
/// of the one before.
pub open spec fn scans_ok(bytes: Seq<u8>, v: Seq<Scanned>) -> bool {
    &&& forall|i: int| 0 <= i < v.len() ==> #[trigger] scan_ok(bytes, v[i])
    &&& forall|i: int| 0 <= i && i + 1 < v.len() ==> scan_end(#[trigger] v[i]) <= scan_start(v[i + 1])
}

/// Every scan ends at or before `at`.
pub open spec fn ends_by(v: Seq<Scanned>, at: int) -> bool {
    forall|i: int| 0 <= i < v.len() ==> scan_end(#[trigger] v[i]) <= at
}

/// Two backticks of a text of valid UTF-8 are char boundaries, and so are the
/// bytes after them.
proof fn lemma_backticks(bytes: Seq<u8>, open: int, close: int)
    requires
        valid_utf8(bytes),
        0 <= open < bytes.len(),
        0 <= close < bytes.len(),
        bytes[open] == 96u8,
        bytes[close] == 96u8,
    ensures
        is_char_boundary(bytes, open),
        is_char_boundary(bytes, open + 1),
        is_char_boundary(bytes, close),
        is_char_boundary(bytes, close + 1),
{
    lemma_ascii_char(bytes, open);
    lemma_ascii_char(bytes, close);
}

/// The strings as byte sequences.
pub open spec fn strings_bytes(v: Seq<String>) -> Seq<Seq<u8>> {
    Seq::new(v.len(), |i: int| encode_utf8(v[i]@))
}

/// The first `$` of `s`.
pub open spec fn dollar_at(s: Seq<u8>) -> Option<int>
    decreases s.len(),
{
    if s.len() == 0 {
        None
    } else if s[0] == 36u8 {
        Some(0int)
    } else {
        match dollar_at(s.skip(1)) {
            Some(j) => Some(j + 1),
            None => None,
        }
    }
}

/// The first of `names` that is `word`.
pub open spec fn index_of(names: Seq<Seq<u8>>, word: Seq<u8>) -> Option<int>
    decreases names.len(),
{
    if names.len() == 0 {
        None
    } else if names[0] == word {
        Some(0int)
    } else {
        match index_of(names.skip(1), word) {
            Some(k) => Some(k + 1),
            None => None,
        }
    }
}

/// What a `$` at the front of `def` reads as: the index of the argument it
/// names and the bytes the reference spans (both `$` included), when the next
/// `$` closes a word that the first of the `names` is, which has a value (of
/// `nvals`).
pub open spec fn replaced(def: Seq<u8>, names: Seq<Seq<u8>>, nvals: int) -> Option<(int, int)> {
    if def.len() == 0 || def[0] != 36u8 {
        None
    } else {
        let after = def.skip(1);
        match dollar_at(after) {
            None => None,
            Some(j) => match index_of(names, after.take(j)) {
                Some(k) => if k < nvals {
                    Some((k, j + 2))
                } else {
                    None
                },
                None => None,
            },
        }
    }
}

/// `substitute`'s reference: read left to right, a reference is replaced by
/// its value and reading goes on after it; any other byte is copied and
/// reading goes on right after it.
pub open spec fn sub(def: Seq<u8>, names: Seq<Seq<u8>>, values: Seq<Seq<u8>>) -> Seq<u8>
    decreases def.len(),
{
    if def.len() == 0 {
        def
    } else {
        match replaced(def, names, values.len() as int) {
            Some((k, n)) if 0 <= k < values.len() && 1 <= n <= def.len() => {
                values[k] + sub(def.skip(n), names, values)
            },
            _ => seq![def[0]] + sub(def.skip(1), names, values),
        }
    }
}

/// Text with no `$` is read as it is, and reads on into what follows.
proof fn lemma_sub_plain(plain: Seq<u8>, rest: Seq<u8>, names: Seq<Seq<u8>>, values: Seq<Seq<u8>>)
    requires
        forall|i: int| 0 <= i < plain.len() ==> plain[i] != 36u8,
    ensures
        sub(plain + rest, names, values) == plain + sub(rest, names, values),
    decreases plain.len(),
{
    if plain.len() > 0 {
        let whole = plain + rest;
        assert(whole[0] == plain[0]);
        assert(replaced(whole, names, values.len() as int) is None);
        assert(whole.skip(1) =~= plain.skip(1) + rest);
        lemma_sub_plain(plain.skip(1), rest, names, values);
        assert(plain =~= seq![plain[0]] + plain.skip(1));
        assert(sub(whole, names, values) =~= plain + sub(rest, names, values));
    }
}

/// `dollar_at` finds the `$` at `j` when none is before it.
proof fn lemma_dollar_at(s: Seq<u8>, j: int)
    requires
        0 <= j < s.len(),
        s[j] == 36u8,
        forall|i: int| 0 <= i < j ==> s[i] != 36u8,
    ensures
        dollar_at(s) == Some(j),
    decreases j,
{
    if j > 0 {
        assert(s.skip(1)[j - 1] == s[j]);
        assert forall|i: int| 0 <= i < j - 1 implies s.skip(1)[i] != 36u8 by {
            assert(s.skip(1)[i] == s[i + 1]);
        }
        lemma_dollar_at(s.skip(1), j - 1);
    }
}

/// `dollar_at` finds none in text without one.
proof fn lemma_no_dollar(s: Seq<u8>)
    requires
        forall|i: int| 0 <= i < s.len() ==> s[i] != 36u8,
    ensures
        dollar_at(s) is None,
    decreases s.len(),
{
    if s.len() > 0 {
        assert forall|i: int| 0 <= i < s.skip(1).len() implies s.skip(1)[i] != 36u8 by {
            assert(s.skip(1)[i] == s[i + 1]);
        }
        lemma_no_dollar(s.skip(1));
    }
}

/// `index_of` finds the name at `k` when none is before it.
proof fn lemma_index_of(names: Seq<Seq<u8>>, word: Seq<u8>, k: int)
    requires
        0 <= k < names.len(),
        names[k] == word,
        forall|i: int| 0 <= i < k ==> names[i] != word,
    ensures
        index_of(names, word) == Some(k),
    decreases k,
{
    if k > 0 {
        assert(names.skip(1)[k - 1] == names[k]);
        assert forall|i: int| 0 <= i < k - 1 implies names.skip(1)[i] != word by {
            assert(names.skip(1)[i] == names[i + 1]);
        }
        lemma_index_of(names.skip(1), word, k - 1);
    }
}

/// `index_of` finds none among names that are none of `word`.
proof fn lemma_no_index(names: Seq<Seq<u8>>, word: Seq<u8>)
    requires
        forall|i: int| 0 <= i < names.len() ==> names[i] != word,
    ensures
        index_of(names, word) is None,
    decreases names.len(),
{
    if names.len() > 0 {
        assert forall|i: int| 0 <= i < names.skip(1).len() implies names.skip(1)[i] != word by {
            assert(names.skip(1)[i] == names[i + 1]);
        }
        lemma_no_index(names.skip(1), word);
    }
}

/// Reading `bytes` from `pos`, the text up to the `$` at `open` is copied.
proof fn lemma_step_plain(
    bytes: Seq<u8>,
    pos: int,
    open: int,
    names: Seq<Seq<u8>>,
    values: Seq<Seq<u8>>,
)
    requires
        0 <= pos <= open < bytes.len(),
        forall|j: int| pos <= j < open ==> bytes[j] != 36u8,
    ensures
        sub(bytes.skip(pos), names, values) == bytes.subrange(pos, open) + sub(
            bytes.skip(open),
            names,
            values,
        ),
{
    assert(bytes.skip(pos) =~= bytes.subrange(pos, open) + bytes.skip(open));
    lemma_sub_plain(bytes.subrange(pos, open), bytes.skip(open), names, values);
}

/// Reading `bytes` from `pos`, a text with no `$` is copied to the end.
proof fn lemma_step_tail(bytes: Seq<u8>, pos: int, names: Seq<Seq<u8>>, values: Seq<Seq<u8>>)
    requires
        0 <= pos <= bytes.len(),
        forall|j: int| pos <= j < bytes.len() ==> bytes[j] != 36u8,
    ensures
        sub(bytes.skip(pos), names, values) == bytes.skip(pos),
{
    lemma_sub_plain(bytes.skip(pos), Seq::empty(), names, values);
    assert(bytes.skip(pos) + Seq::<u8>::empty() =~= bytes.skip(pos));
    assert(sub(Seq::<u8>::empty(), names, values) =~= Seq::<u8>::empty());
}

/// A reference at `open` that ends at `next` is replaced by its value.
proof fn lemma_step_ref(
    bytes: Seq<u8>,
    open: int,
    next: int,
    k: int,
    names: Seq<Seq<u8>>,
    values: Seq<Seq<u8>>,
)
    requires
        0 <= open < next <= bytes.len(),
        0 <= k < values.len(),
        replaced(bytes.skip(open), names, values.len() as int) == Some((k, next - open)),
    ensures
        sub(bytes.skip(open), names, values) == values[k] + sub(bytes.skip(next), names, values),
{
    let t = bytes.skip(open);
    assert(t.skip(next - open) =~= bytes.skip(next));
}

/// A `$` at `open` that is no reference is kept, and reading goes on after it.
proof fn lemma_step_keep(bytes: Seq<u8>, open: int, names: Seq<Seq<u8>>, values: Seq<Seq<u8>>)
    requires
        0 <= open < bytes.len(),
        bytes[open] == 36u8,
        replaced(bytes.skip(open), names, values.len() as int) is None,
    ensures
        sub(bytes.skip(open), names, values) == seq![36u8] + sub(
            bytes.skip(open + 1),
            names,
            values,
        ),
{
    let t = bytes.skip(open);
    assert(t.skip(1) =~= bytes.skip(open + 1));
    assert(t[0] == 36u8);
}

} // verus!

