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

/// The text an `iseval` macro's call stands for in an expansion, before its
/// name: its result is computed by Splunk and unknown offline.
pub const ISEVAL_PLACEHOLDER: &str = "opentide_iseval_";

/// The token a definition's `$arg$` is replaced by for its standalone check.
pub const NEUTRAL_ARGUMENT: &str = "opentide_arg";

/// A macro's sharing: who can call it.
#[verus_verify]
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
#[verus_verify]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Origin {
    /// An enabled `[[macros]]` entry of `platforms/splunk.toml`, by its
    /// index among the file's entries (all of them, disabled ones included).
    File(usize),
    /// The tenant's committed snapshot.
    Snapshot,
}

/// One macro: an entry of the file, or a stanza of a tenant's snapshot.
#[verus_verify]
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
#[verus_verify]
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
/// name lies between its backticks. And none is missed (`scans_are`): they are
/// those of the reference scan `calls_from`, in its order, each a call with
/// the name and the arguments `read_call` reads between its backticks, or
/// malformed when it reads none there.
#[must_use]
#[expect(clippy::too_many_lines, reason = "the proof is a third of the body")]
#[verus_spec(out =>
    ensures
        scans_ok(text.spec_bytes(), out@),
        scans_are(text.spec_bytes(), out@, calls_from(text.spec_bytes(), 0, false)),
)]
pub fn calls(text: &str) -> Vec<Scanned> {
    let bytes = text.as_bytes();
    proof! { vstd::utf8::encode_utf8_valid_utf8(text@); }
    let mut out: Vec<Scanned> = Vec::new();
    let mut quoted = false;
    let mut at = 0;
    #[expect(
        clippy::byte_char_slices,
        reason = "Verus does not read byte-string literals"
    )]
    let tick = [b'`'];
    proof! { assert(tick@ =~= seq![96u8]); }
    proof_decl! { let ghost mut done = Seq::<Placed>::empty(); }
    proof! { assert(done + calls_from(bytes@, 0, false) =~= calls_from(bytes@, 0, false)); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            at <= bytes@.len(),
            tick@ == seq![96u8],
            valid_utf8(bytes@),
            bytes@ == text.spec_bytes(),
            scans_ok(bytes@, out@),
            ends_by(out@, at as int),
            scans_are(bytes@, out@, done),
            calls_from(bytes@, 0, false) == done + calls_from(bytes@, at as int, quoted),
        decreases bytes@.len() - at,
    ))]
    while at < bytes.len() {
        let byte = bytes[at];
        if byte == b'\\' {
            proof! {
                assert(calls_from(bytes@, at + 2, quoted) == calls_from(
                    bytes@,
                    if at + 2 < bytes@.len() { at + 2 } else { bytes@.len() as int },
                    quoted,
                ));
            }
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
                #[expect(
                    clippy::byte_char_slices,
                    reason = "Verus does not read byte-string literals"
                )]
                let ticks = [b'`', b'`', b'`'];
                proof! { assert(ticks@ =~= seq![96u8, 96u8, 96u8]); }
                at = match find_from(bytes, at + 3, ticks.as_slice()) {
                    Some(end) => end + 3,
                    None => bytes.len(),
                };
            } else if let Some(close) = closing_backtick(bytes, at + 1) {
                proof! { lemma_backticks(bytes@, at as int, close as int); }
                out.push(call_at(text, at, close));
                proof! {
                    let one: Placed = (at as int, close + 1, true);
                    let rest = calls_from(bytes@, close + 1, false);
                    assert(done + (seq![one] + rest) =~= done.push(one) + rest);
                    done = done.push(one);
                }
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
                proof! {
                    let one: Placed = (at as int, close + 1, false);
                    let rest = calls_from(bytes@, close + 1, false);
                    assert(done + (seq![one] + rest) =~= done.push(one) + rest);
                    done = done.push(one);
                }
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
                proof! {
                    let one: Placed = (at as int, bytes@.len() as int, false);
                    let rest = calls_from(bytes@, bytes@.len() as int, false);
                    assert(done + seq![one] =~= done.push(one) + rest);
                    done = done.push(one);
                }
                at = bytes.len();
            }
        } else {
            at += 1;
        }
    }
    proof! { assert(done + calls_from(bytes@, at as int, quoted) =~= done); }
    out
}

/// The first occurrence of `needle` in `bytes` at or after `from`: the
/// trusted memchr search (`datasets::find`) over the rest.
#[verus_spec(r =>
    requires
        from <= bytes@.len(),
        needle@.len() > 0,
    ensures
        r is Some ==> from <= r->Some_0 && occurs_at(bytes@, needle@, r->Some_0 as int),
        (r is Some) == (next_of(bytes@, needle@, from as int) is Some),
        r is Some ==> next_of(bytes@, needle@, from as int) == Some(r->Some_0 as int),
)]
fn find_from(bytes: &[u8], from: usize, needle: &[u8]) -> Option<usize> {
    let rest = vstd::slice::slice_subrange(bytes, from, bytes.len());
    let found = crate::datasets::find(rest, needle);
    proof! {
        assert(rest@ == bytes@.subrange(from as int, bytes@.len() as int));
        // An occurrence in the rest is one in the text, `from` bytes on.
        assert forall|j: int| from <= j && #[trigger] occurs_at(bytes@, needle@, j) implies occurs_at(
            rest@,
            needle@,
            j - from,
        ) by {
            assert(bytes@.subrange(j, j + needle@.len()) =~= rest@.subrange(
                j - from,
                j - from + needle@.len(),
            ));
        }
        if let Some(k) = found {
            assert(bytes@.subrange(from + k, from + k + needle@.len()) =~= rest@.subrange(
                k as int,
                k + needle@.len(),
            ));
            lemma_next_of(bytes@, needle@, from as int, Some(from + k));
        } else {
            lemma_next_of(bytes@, needle@, from as int, None);
        }
    }
    Some(from + found?)
}

/// The backtick that closes a call whose content starts at `from`: the next
/// one outside a double-quoted argument, a backslash escaping the next byte.
#[verus_spec(r =>
    requires
        from <= bytes@.len(),
    ensures
        r is Some ==> from <= r->Some_0 < bytes@.len() && bytes@[r->Some_0 as int] == 96u8,
        (r is Some) == (closing_from(bytes@, from as int, false) is Some),
        r is Some ==> closing_from(bytes@, from as int, false) == Some(r->Some_0 as int),
)]
fn closing_backtick(bytes: &[u8], from: usize) -> Option<usize> {
    let mut quoted = false;
    let mut at = from;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            from <= at <= bytes@.len(),
            closing_from(bytes@, from as int, false) == closing_from(bytes@, at as int, quoted),
        decreases bytes@.len() - at,
    ))]
    while at < bytes.len() {
        let byte = bytes[at];
        if byte == b'\\' {
            proof! {
                assert(closing_from(bytes@, at + 2, quoted) == closing_from(
                    bytes@,
                    if at + 2 < bytes@.len() { at + 2 } else { bytes@.len() as int },
                    quoted,
                ));
            }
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
/// reading of. It claims that the name lies in `inner`, after `lead` bytes,
/// and that what it reads is a function of the text (`read_of`).
#[verus_verify(external_body)]
#[verus_spec(r =>
    ensures
        r is Ok ==> r->Ok_0.lead + vstd::utf8::encode_utf8(r->Ok_0.name@).len()
            <= inner.spec_bytes().len(),
        r is Err ==> read_of(inner.spec_bytes()) is None,
        r is Ok ==> read_of(inner.spec_bytes()) == Some(
            (r->Ok_0.lead as int, r->Ok_0.name@, texts(r->Ok_0.args@)),
        ),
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
        scan_is(text.spec_bytes(), r, (open as int, close + 1, true)),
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
#[verus_verify]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Found<'a> {
    /// A macro of the file or of the tenant's snapshot.
    Macro(&'a Macro),
    /// Only the bundled catalogue knows it: the call is not expanded.
    Catalogue,
}

/// Why a call does not resolve on a tenant.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::allow(autoderive_clone_without_spec))]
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
#[expect(
    clippy::manual_unwrap_or_default,
    reason = "the proof step sits in the arm"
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
    let mut out = String::with_capacity(if definition.len() < cap {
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
#[expect(clippy::ptr_arg, reason = "a `String` is what Verus gives a length to")]
#[expect(
    clippy::needless_as_bytes,
    reason = "the slice's length is the exact one"
)]
fn byte_len(text: &String) -> usize {
    text.as_str().as_bytes().len()
}

/// The bytes of `text`, as [`byte_len`] counts them.
#[verus_spec(r => ensures r == text.spec_bytes().len())]
#[expect(
    clippy::needless_as_bytes,
    reason = "the slice's length is the exact one"
)]
fn byte_len_str(text: &str) -> usize {
    text.as_bytes().len()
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
        #[expect(
            clippy::redundant_as_str,
            reason = "Verus reads `as_str`, not `as_bytes` on a `String`"
        )]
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
    #[expect(clippy::question_mark, reason = "the proof steps sit in the else")]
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
#[verus_verify]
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
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::allow(autoderive_clone_without_spec))]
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
#[verus_verify]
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

#[verus_verify]
impl Expanded {
    /// The innermost piece that holds the byte `at` of [`Self::text`]: the
    /// first of the shortest ones.
    #[must_use]
    #[verus_spec(r =>
        ensures
            r is None ==> forall|j: int|
                0 <= j < self.pieces@.len() ==> !held(#[trigger] self.pieces@[j], at as int),
            r is Some ==> exists|i: int|
                0 <= i < self.pieces@.len() && #[trigger] self.pieces@[i] == *r.unwrap()
                    && held(self.pieces@[i], at as int)
                    && (forall|j: int|
                        0 <= j < self.pieces@.len() && held(#[trigger] self.pieces@[j], at as int)
                            ==> piece_len(self.pieces@[i]) <= piece_len(self.pieces@[j]))
                    && (forall|j: int|
                        0 <= j < i && held(#[trigger] self.pieces@[j], at as int)
                            ==> piece_len(self.pieces@[i]) < piece_len(self.pieces@[j])),
    )]
    pub fn piece_at(&self, at: usize) -> Option<&Piece> {
        let mut best: Option<usize> = None;
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= self.pieces@.len(),
                best is None ==> forall|j: int|
                    0 <= j < i ==> !held(#[trigger] self.pieces@[j], at as int),
                best is Some ==> {
                    let b = best.unwrap() as int;
                    &&& 0 <= b < i
                    &&& held(self.pieces@[b], at as int)
                    &&& forall|j: int|
                        0 <= j < i && held(#[trigger] self.pieces@[j], at as int)
                            ==> piece_len(self.pieces@[b]) <= piece_len(self.pieces@[j])
                    &&& forall|j: int|
                        0 <= j < b && held(#[trigger] self.pieces@[j], at as int)
                            ==> piece_len(self.pieces@[b]) < piece_len(self.pieces@[j])
                },
            decreases self.pieces@.len() - i,
        ))]
        while i < self.pieces.len() {
            let piece = &self.pieces[i];
            if piece.range.start <= at && at < piece.range.end {
                let better = match best {
                    None => true,
                    Some(b) => {
                        let held = &self.pieces[b];
                        piece.range.end - piece.range.start < held.range.end - held.range.start
                    }
                };
                if better {
                    best = Some(i);
                }
            }
            i += 1;
        }
        match best {
            Some(b) => Some(&self.pieces[b]),
            None => None,
        }
    }

    /// The outermost pieces, in order.
    #[verus_verify(external)]
    pub fn outermost(&self) -> impl Iterator<Item = &Piece> {
        self.pieces.iter().filter(|piece| piece.chain.len() == 1)
    }

    /// The offset of the search that the byte `at` of [`Self::text`] comes
    /// from, outside every piece (inside one, the call's start).
    ///
    /// Proved for the pieces [`expand`] writes (`map_wf`, a search of `n`
    /// bytes): `at` up to the text's end maps into `0..=n`; the byte inside
    /// an outermost piece maps to its call's start; outside every piece, to
    /// its own place less the growth of the pieces before it. Where a piece
    /// would lie outside the text it does not panic, and returns what the
    /// walk reached.
    #[must_use]
    #[verus_spec(r =>
        ensures
            forall|n: int|
                n <= usize::MAX && #[trigger] map_wf(self.pieces@, tl(*self), n)
                    && at <= tl(*self) ==> r <= n,
            forall|n: int, k: int|
                #![trigger map_wf(self.pieces@, tl(*self), n), self.pieces@[k]]
                n <= usize::MAX && map_wf(self.pieces@, tl(*self), n) && 0 <= k
                    < self.pieces@.len() && is_outer(self.pieces@[k])
                    && held(self.pieces@[k], at as int) ==> r == self.pieces@[k].call.start,
            forall|n: int|
                n <= usize::MAX && #[trigger] map_wf(self.pieces@, tl(*self), n)
                    && at <= tl(*self) && (forall|k: int|
                    0 <= k < self.pieces@.len() && is_outer(#[trigger] self.pieces@[k])
                        ==> !held(self.pieces@[k], at as int)) ==> r == at
                    - shift_upto(self.pieces@, at as int),
    )]
    pub fn source_offset(&self, at: usize) -> usize {
        proof_decl! {
            let ghost n = tl(*self) - shift_of(self.pieces@);
            let ghost wf = n <= usize::MAX && map_wf(self.pieces@, tl(*self), n);
        }
        let mut ain: usize = 0;
        let mut aout: usize = 0;
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= self.pieces@.len(),
                ain <= at,
                n == tl(*self) - shift_of(self.pieces@),
                wf == (n <= usize::MAX && map_wf(self.pieces@, tl(*self), n)),
                wf ==> ain as int - aout as int == shift_of(self.pieces@.take(i as int)),
                forall|j: int|
                    0 <= j < i && is_outer(#[trigger] self.pieces@[j])
                        ==> self.pieces@[j].range.end <= at,
            decreases self.pieces@.len() - i,
        ))]
        while i < self.pieces.len() {
            let piece = &self.pieces[i];
            proof! {
                assert forall|n2: int| #[trigger] map_wf(self.pieces@, tl(*self), n2) implies n2 == n by {
                    lemma_map_n(self.pieces@, tl(*self), n2);
                }
            }
            proof! { if !is_outer(self.pieces@[i as int]) { lemma_walk_inner(self.pieces@, i as int); } }
            if piece.chain.len() == 1 {
                if at < piece.range.start {
                    proof! { if wf { lemma_walk_before(self.pieces@, tl(*self), n, i as int, at as int, ain, aout); } }
                    return step_from(aout, at - ain);
                }
                if at < piece.range.end {
                    proof! { if wf { lemma_walk_inside(self.pieces@, tl(*self), n, i as int, at as int); } }
                    return piece.call.start;
                }
                proof! { if wf { lemma_walk_past(self.pieces@, tl(*self), n, i as int, ain, aout); } }
                ain = piece.range.end;
                aout = piece.call.end;
            }
            i += 1;
        }
        proof! {
            assert forall|n2: int| #[trigger] map_wf(self.pieces@, tl(*self), n2) implies n2 == n by {
                lemma_map_n(self.pieces@, tl(*self), n2);
            }
        }
        proof! { if wf { lemma_walk_end(self.pieces@, tl(*self), n, at as int, ain, aout); } }
        step_from(aout, at - ain)
    }

    /// The outermost piece that holds the byte `at` of [`Self::text`].
    #[verus_spec(r =>
        ensures
            r is Some ==> r.unwrap() < self.pieces@.len()
                && is_outer(self.pieces@[r.unwrap() as int])
                && held(self.pieces@[r.unwrap() as int], at as int),
            r is None ==> outside(self.pieces@, at as int),
    )]
    fn outer_at(&self, at: usize) -> Option<usize> {
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= self.pieces@.len(),
                forall|j: int|
                    0 <= j < i && is_outer(#[trigger] self.pieces@[j])
                        ==> !held(self.pieces@[j], at as int),
            decreases self.pieces@.len() - i,
        ))]
        while i < self.pieces.len() {
            let piece = &self.pieces[i];
            if piece.chain.len() == 1 && piece.range.start <= at && at < piece.range.end {
                return Some(i);
            }
            i += 1;
        }
        None
    }

    /// Where the search writes the bytes `start..end` of [`Self::text`]: a
    /// part a macro wrote is where its outermost call is, whole.
    ///
    /// Proved for the pieces [`expand`] writes (`map_wf`, a search of `n`
    /// bytes): the range is one of the search (`r.0 <= r.1 <= n`); a range
    /// inside an outermost piece is its whole call; one that touches no piece
    /// is itself, moved, and as long; and where only one end is inside a
    /// piece, that end is its call's (`placed`). An empty range is where its byte is: the
    /// call that holds it, or nothing at its place.
    #[must_use]
    #[verus_spec(r =>
        ensures
            r.0 <= r.1,
            forall|n: int|
                n <= usize::MAX && #[trigger] map_wf(self.pieces@, tl(*self), n)
                    && start <= end <= tl(*self) ==> placed(
                    self.pieces@,
                    n,
                    start as int,
                    end as int,
                    r.0 as int,
                    r.1 as int,
                ),
    )]
    pub fn source_range(&self, start: usize, end: usize) -> (usize, usize) {
        // The proof reads neither: they are the lemma's.
        verus_exec_expr! { { hide(map_wf); hide(placed); } };
        let from = self.source_offset(start);
        let last = if start < end { end - 1 } else { start };
        let to = match self.outer_at(last) {
            Some(i) => self.pieces[i].call.end,
            None if start < end => step_from(self.source_offset(last), 1),
            None => from,
        };
        proof! {
            let ps = self.pieces@;
            assert forall|n: int|
                n <= usize::MAX && #[trigger] map_wf(ps, tl(*self), n) && start <= end
                    <= tl(*self) implies from <= to && placed(ps, n, start as int, end as int, from as int, to as int) by {
                lemma_one_outer(ps, tl(*self), n, last as int);
                lemma_range(ps, tl(*self), n, start as int, last as int);
                lemma_placed(ps, tl(*self), n, start as int, end as int, from as int, to as int);
            }
        }
        (from, if to < from { from } else { to })
    }

    /// The innermost piece that covers the bytes `start..end` of
    /// [`Self::text`]. Its chain is every macro whose expansion they are in,
    /// outermost first.
    ///
    /// Proved for the pieces [`expand`] writes (`tree`): the chain is the
    /// names of the pieces that cover the range, in their order, no more and
    /// no fewer (`macros_over`).
    #[must_use]
    #[verus_spec(r =>
        ensures
            r is Some ==> self.pieces@.contains(*r.unwrap())
                && covers(*r.unwrap(), start as int, end as int),
            forall|hi: int| #[trigger]
                tree(self.pieces@, Seq::empty(), hi) && start <= end ==> macros_over(
                    self.pieces@,
                    start as int,
                    end as int,
                ) == chain_of(r),
    )]
    pub fn piece_over(&self, start: usize, end: usize) -> Option<&Piece> {
        let mut best: Option<usize> = None;
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= self.pieces@.len(),
                last_over(self.pieces@, i as int, start as int, end as int, best),
                forall|hi: int| #[trigger]
                    tree(self.pieces@, Seq::empty(), hi) && start <= end ==> macros_over(
                        self.pieces@.take(i as int),
                        start as int,
                        end as int,
                    ) == names_at(self.pieces@, best),
            decreases self.pieces@.len() - i,
        ))]
        while i < self.pieces.len() {
            let piece = &self.pieces[i];
            proof! {
                assert(self.pieces@.take(i + 1).drop_last() =~= self.pieces@.take(i as int));
                assert forall|hi: int| #[trigger]
                    tree(self.pieces@, Seq::empty(), hi) && start <= end && covers(*piece, start as int, end as int)
                    implies names_at(self.pieces@, best).push(piece.chain@.last()@)
                    == texts(piece.chain@) by {
                    lemma_next_over(self.pieces@, hi, i as int, start as int, end as int, best);
                }
            }
            if piece.range.start <= start && start < piece.range.end && end <= piece.range.end {
                best = Some(i);
            }
            i += 1;
        }
        proof! { assert(self.pieces@.take(i as int) =~= self.pieces@); }
        match best {
            Some(b) => Some(&self.pieces[b]),
            None => None,
        }
    }
}

/// `from` and then `by` more bytes, or the end of the offsets if there are no
/// more.
#[verus_spec(r =>
    ensures
        from as int + by as int <= usize::MAX ==> r == from + by,
        from as int + by as int > usize::MAX ==> r == usize::MAX,
)]
fn step_from(from: usize, by: usize) -> usize {
    from.saturating_add(by)
}

/// The identity of a macro being expanded: (name, arity, app).
type Identity = (String, usize, String);

/// Why an outermost call is not expanded at all.
#[verus_verify]
struct Stop {
    code: &'static str,
    message: String,
}

/// What an expansion has spent so far.
#[verus_verify]
struct Expander<'a> {
    resolver: Resolver<'a>,
    /// The search's own length: the proofs' bound on every position of the
    /// expanded text (`search + grown`). The field exists in a proof run alone
    /// (`verus_keep_ghost`): no plain code reads it.
    #[cfg(verus_keep_ghost)]
    search: usize,
    /// The calls expanded so far in the search, those undone by a stop too:
    /// [`CALL_LIMIT`] bounds the work, not only what is kept.
    spent: usize,
    /// The bytes of the macros' texts the expansion holds, each counted in
    /// full when it is built: [`SIZE_LIMIT`] bounds what is built, and with it
    /// what is written. A stop gives the outermost call's bytes back.
    grown: usize,
}

/// What a search is resolved against: the workspace's macros and snapshots,
/// the tenant and the bundled catalogue. Trusted (docs/internal/proofs.md):
/// resolving a call (`resolve`, `pick`, the `BTreeMap` and `Arc` behind
/// them) and writing a message (`format!`) are functions of their arguments
/// and nothing else is claimed of them.
#[verus_verify(external_body)]
struct Resolver<'a> {
    workspace: &'a MacroWorkspace,
    tenant: &'a Tenant,
    catalogue: Catalogue<'a>,
}

impl<'a> Resolver<'a> {
    /// The resolver of `workspace`, `tenant` and `catalogue`: plain code,
    /// since the catalogue's `dyn Fn` is outside what Verus reads.
    fn new(
        workspace: &'a MacroWorkspace,
        tenant: &'a Tenant,
        catalogue: Catalogue<'a>,
    ) -> Resolver<'a> {
        Resolver {
            workspace,
            tenant,
            catalogue,
        }
    }
}

#[verus_verify]
impl<'a> Resolver<'a> {
    /// What the call (`name`, `arity`) resolves to on the tenant.
    #[verus_verify(external_body)]
    fn resolve(&self, name: &str, arity: usize) -> Result<Found<'a>, Unresolved> {
        resolve(self.workspace, self.tenant, name, arity, self.catalogue)
    }

    /// The identity of `m` on the tenant: (name, arity, app).
    #[verus_verify(external_body)]
    fn identity(&self, m: &Macro) -> Identity {
        (
            m.name.clone(),
            m.arity(),
            m.app_on(&self.tenant.app).to_owned(),
        )
    }

    /// Why the call to `stanza` is a cycle, down the `chain` of the macros
    /// being expanded.
    #[verus_verify(external_body)]
    #[expect(
        clippy::ptr_arg,
        reason = "Verus reads a `&Vec` in a contract, not a slice"
    )]
    fn cycle(&self, chain: &Vec<String>, stanza: &str) -> Stop {
        let mut path = chain.clone();
        path.push(stanza.to_owned());
        Stop {
            code: crate::codes::SPLUNK_MACRO_CYCLE,
            message: format!(
                "the expansion of `{}` on tenant '{}' calls `{stanza}` again, which is being expanded",
                path.join("` → `"),
                self.tenant.name,
            ),
        }
    }

    /// Why the call to `stanza` nests too deep.
    #[verus_verify(external_body)]
    #[expect(
        clippy::ptr_arg,
        reason = "Verus reads a `&Vec` in a contract, not a slice"
    )]
    fn too_deep(&self, chain: &Vec<String>, stanza: &str) -> Stop {
        Stop {
            code: crate::codes::SPLUNK_MACRO_DEPTH,
            message: format!(
                "the expansion of `{}` on tenant '{}' nests deeper than {DEPTH_LIMIT} macros",
                chain.first().map_or(stanza, String::as_str),
                self.tenant.name
            ),
        }
    }

    /// Why the call to `stanza` is past the search's budget.
    #[verus_verify(external_body)]
    #[expect(
        clippy::ptr_arg,
        reason = "Verus reads a `&Vec` in a contract, not a slice"
    )]
    fn too_big(&self, chain: &Vec<String>, stanza: &str) -> Stop {
        Stop {
            code: crate::codes::SPLUNK_MACRO_DEPTH,
            message: format!(
                "the expansion of `{}` on tenant '{}' grows past {CALL_LIMIT} calls or {SIZE_LIMIT} bytes",
                chain.first().map_or(stanza, String::as_str),
                self.tenant.name
            ),
        }
    }

    /// Why a search too long for its sums to be counted (past half of what a
    /// `usize` counts) is returned as written.
    #[verus_verify(external_body)]
    fn too_long(&self) -> Stop {
        Stop {
            code: crate::codes::SPLUNK_MACRO_DEPTH,
            message: format!(
                "the search on tenant '{}' is too long for its macros to be expanded: its calls are left as written",
                self.tenant.name
            ),
        }
    }

    /// `message`, naming the macros expanded down to it (`chain`) when it is
    /// inside an expansion.
    #[verus_verify(external_body)]
    #[expect(
        clippy::ptr_arg,
        reason = "Verus reads a `&Vec` in a contract, not a slice"
    )]
    fn in_expansion(&self, chain: &Vec<String>, message: &str) -> String {
        if chain.is_empty() {
            message.to_owned()
        } else {
            format!("in the expansion of `{}`: {message}", chain.join("` → `"))
        }
    }
}

/// The code of a call that is no call. Trusted: a constant of
/// `crate::codes`, which Verus does not read.
#[verus_verify(external_body)]
fn code_call() -> &'static str {
    crate::codes::SPLUNK_MACRO_CALL
}

/// What an `iseval` macro's call stands for in the expansion. Trusted: a
/// function of the macro's name.
#[verus_verify(external_body)]
fn iseval_text(name: &str) -> String {
    format!("\"{ISEVAL_PLACEHOLDER}{name}\"")
}

/// Whether `identity` is among `stack`. Trusted: a comparison of tuples of
/// strings and numbers, a function of its arguments.
#[verus_verify(external_body)]
#[expect(
    clippy::ptr_arg,
    reason = "Verus reads a `&Vec` in a contract, not a slice"
)]
fn on_stack(stack: &Vec<Identity>, identity: &Identity) -> bool {
    stack.contains(identity)
}

/// The stanza of `m`. Trusted: a function of its argument.
#[verus_verify(external_body)]
fn stanza_of(m: &Macro) -> String {
    m.stanza()
}

#[verus_verify]
impl<'a> Expander<'a> {
    /// A call to a macro already being expanded is a cycle; one nested
    /// deeper than [`DEPTH_LIMIT`], or one past the search's call budget
    /// ([`CALL_LIMIT`]), stops the expansion too.
    #[verus_spec(r =>
        requires
            old(self).wf(),
            stack@.len() <= DEPTH_LIMIT,
        ensures
            final(self).wf(),
            final(self).grown == old(self).grown,
            final(self).search == old(self).search,
            r is Ok ==> stack@.len() < DEPTH_LIMIT && final(self).spent == old(self).spent + 1,
            r is Err ==> final(self).spent == old(self).spent,
    )]
    fn guard(
        &mut self,
        stack: &Vec<Identity>,
        chain: &Vec<String>,
        identity: &Identity,
        stanza: &str,
    ) -> Result<(), Stop> {
        if on_stack(stack, identity) {
            return Err(self.resolver.cycle(chain, stanza));
        }
        if stack.len() >= DEPTH_LIMIT {
            return Err(self.resolver.too_deep(chain, stanza));
        }
        if self.spent >= CALL_LIMIT {
            return Err(self.resolver.too_big(chain, stanza));
        }
        self.spent += 1;
        Ok(())
    }

    /// A finding at the outermost call `at`; inside an expansion, the
    /// message names the macros it is in.
    #[verus_spec(
        ensures
            final(out).text == old(out).text,
            final(out).pieces == old(out).pieces,
    )]
    fn note(
        &self,
        out: &mut Expanded,
        at: &Range<usize>,
        chain: &Vec<String>,
        code: &'static str,
        severity: Severity,
        message: &str,
    ) {
        let message = self.resolver.in_expansion(chain, message);
        out.findings.push(CallFinding {
            span: Range {
                start: at.start,
                end: at.end,
            },
            code,
            severity,
            message,
        });
    }

    /// The macro `call` resolves to, when it is to be expanded: any finding
    /// the resolution makes is noted, and the call stays as written when it
    /// does not resolve or only the catalogue knows it.
    #[verus_spec(
        ensures
            final(out).text == old(out).text,
            final(out).pieces == old(out).pieces,
    )]
    fn resolve_call(
        &self,
        call: &Call,
        out: &mut Expanded,
        at: &Range<usize>,
        chain: &Vec<String>,
    ) -> Option<&'a Macro> {
        match self.resolver.resolve(call.name.as_str(), call.args.len()) {
            Ok(Found::Macro(m)) => Some(m),
            Ok(Found::Catalogue) => None,
            Err(unresolved) => {
                self.note(
                    out,
                    at,
                    chain,
                    unresolved.code,
                    unresolved.severity,
                    unresolved.message.as_str(),
                );
                None
            }
        }
    }

    /// Writes `text` (a macro's substituted definition) to `out`, its calls
    /// expanded. `stack` holds the macros being expanded, `chain` their
    /// stanzas; `at` is the outermost call, for pieces and findings. A stop
    /// is the caller's: `out` is a scratch the caller drops.
    #[verus_spec(r =>
        requires
            old(self).wf(),
            old(stack)@.len() == old(chain)@.len(),
            1 <= old(stack)@.len() <= DEPTH_LIMIT,
            base + tl(*old(out)) + text.spec_bytes().len() <= old(self).search + old(self).grown,
            tree(old(out).pieces@, texts(old(chain)@), base + tl(*old(out))),
        ensures
            final(self).wf(),
            final(self).search == old(self).search,
            final(self).spent >= old(self).spent,
            final(self).grown >= old(self).grown,
            final(stack)@ == old(stack)@,
            final(chain)@ == old(chain)@,
            r is Ok ==> {
                &&& tree(final(out).pieces@, texts(old(chain)@), base + tl(*final(out)))
                &&& tl(*old(out)) <= tl(*final(out))
                &&& tl(*final(out)) <= tl(*old(out)) + text.spec_bytes().len()
                    + (final(self).grown - old(self).grown)
                &&& final(out).pieces@.len() >= old(out).pieces@.len()
                &&& final(out).pieces@.take(old(out).pieces@.len() as int) == old(out).pieces@
                &&& pieces_in(
                    final(out).pieces@,
                    old(out).pieces@.len() as int,
                    base + tl(*old(out)),
                    base + tl(*final(out)),
                    *at,
                    old(chain)@.len() + 1,
                )
                &&& final(out).pieces@.len() - old(out).pieces@.len()
                    <= final(self).spent - old(self).spent
            },
        decreases DEPTH_LIMIT - stack@.len(), 1int,
    )]
    fn write(
        &mut self,
        text: &str,
        out: &mut Expanded,
        base: usize,
        stack: &mut Vec<Identity>,
        chain: &mut Vec<String>,
        at: &Range<usize>,
    ) -> Result<(), Stop> {
        proof! { vstd::utf8::encode_utf8_valid_utf8(text@); }
        let scans = calls(text);
        let size = byte_len_str(text);
        proof! { vstd::utf8::is_char_boundary_start_end_of_seq(text.spec_bytes()); }
        let mut copied = 0;
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= scans@.len(),
                size == text.spec_bytes().len(),
                valid_utf8(text.spec_bytes()),
                scans_ok(text.spec_bytes(), scans@),
                copied == if i == 0 { 0int } else { scan_end(scans@[i - 1]) },
                copied <= size,
                is_char_boundary(text.spec_bytes(), copied as int),
                is_char_boundary(text.spec_bytes(), size as int),
                self.wf(),
                self.search == old(self).search,
                self.spent >= old(self).spent,
                self.grown >= old(self).grown,
                stack@ == old(stack)@,
                chain@ == old(chain)@,
                stack@.len() == chain@.len(),
                stack@.len() <= DEPTH_LIMIT,
                base + tl(*old(out)) + size <= self.search + old(self).grown,
                tl(*old(out)) <= tl(*out),
                tl(*out) <= tl(*old(out)) + copied + (self.grown - old(self).grown),
                out.pieces@.len() >= old(out).pieces@.len(),
                out.pieces@.take(old(out).pieces@.len() as int) == old(out).pieces@,
                pieces_in(
                    out.pieces@,
                    old(out).pieces@.len() as int,
                    base + tl(*old(out)),
                    base + tl(*out),
                    *at,
                    old(chain)@.len() + 1,
                ),
                out.pieces@.len() - old(out).pieces@.len() <= self.spent - old(self).spent,
                tree(out.pieces@, texts(chain@), base + tl(*out)),
            decreases scans@.len() - i,
        ))]
        while i < scans.len() {
            let scanned = &scans[i];
            let span = scanned.span();
            proof! {
                assert(scan_ok(text.spec_bytes(), scans@[i as int]));
                assert(*scanned == scans@[i as int]);
            }
            proof_decl! {
                let ghost before = out.pieces@;
                let ghost hi0 = base + tl(*out);
            }
            push_cut(&mut out.text, text, copied, span.start);
            proof! { lemma_tree_grow(before, texts(chain@), hi0, base + tl(*out)); }
            proof_decl! { let ghost hi1 = base + tl(*out); }
            copied = span.end;
            match scanned {
                Scanned::Malformed { message, .. } => {
                    self.note(
                        out,
                        at,
                        chain,
                        code_call(),
                        Severity::Error,
                        message.as_str(),
                    );
                    push_cut(&mut out.text, text, span.start, span.end);
                    proof! {
                        assert(out.pieces@ =~= before);
                        lemma_tree_grow(before, texts(chain@), hi1, base + tl(*out));
                        assert(before.take(before.len() as int) =~= before);
                        lemma_pieces_extend(before, out.pieces@, old(out).pieces@.len() as int, base + tl(*old(out)), hi0, base + tl(*out), *at, old(chain)@.len() + 1, base + tl(*old(out)));
                    }
                }
                Scanned::Call(call) => match self.resolve_call(call, out, at, chain) {
                    None => {
                        push_cut(&mut out.text, text, span.start, span.end);
                        proof! {
                            assert(out.pieces@ =~= before);
                            lemma_tree_grow(before, texts(chain@), hi1, base + tl(*out));
                            assert(before.take(before.len() as int) =~= before);
                            lemma_pieces_extend(before, out.pieces@, old(out).pieces@.len() as int, base + tl(*old(out)), hi0, base + tl(*out), *at, old(chain)@.len() + 1, base + tl(*old(out)));
                        }
                    }
                    Some(m) => {
                        proof_decl! { let ghost lo2 = base + tl(*out); }
                        self.expand_call(m, &call.args, out, base, stack, chain, at)?;
                        proof! {
                            lemma_pieces_extend(before, out.pieces@, old(out).pieces@.len() as int, base + tl(*old(out)), hi0, base + tl(*out), *at, old(chain)@.len() + 1, lo2);
                        }
                    }
                },
            }
            i += 1;
        }
        proof_decl! { let ghost hi0 = base + tl(*out); }
        push_cut(&mut out.text, text, copied, size);
        proof! { lemma_tree_grow(out.pieces@, texts(chain@), hi0, base + tl(*out)); }
        Ok(())
    }

    /// Expands the call to `m` with `args` into `out`, whose text starts at
    /// `base` of the expanded search: the macro's text is written to a
    /// scratch of its own, which `out` takes whole (with its piece and the
    /// pieces and findings in it) when the macro expands, and drops, `out`
    /// as it was, when it stops.
    #[verus_spec(r =>
        requires
            old(self).wf(),
            old(stack)@.len() == old(chain)@.len(),
            old(stack)@.len() <= DEPTH_LIMIT,
            base + tl(*old(out)) <= old(self).search + old(self).grown,
            tree(old(out).pieces@, texts(old(chain)@), base + tl(*old(out))),
        ensures
            final(self).wf(),
            final(self).search == old(self).search,
            final(self).spent >= old(self).spent,
            final(stack)@ == old(stack)@,
            final(chain)@ == old(chain)@,
            r is Err ==> {
                &&& *final(out) == *old(out)
                &&& final(self).grown == old(self).grown
            },
            r is Ok ==> {
                &&& tree(final(out).pieces@, texts(old(chain)@), base + tl(*final(out)))
                &&& 0 <= tl(*final(out)) - tl(*old(out)) <= final(self).grown - old(self).grown
                &&& final(out).pieces@.len() > old(out).pieces@.len()
                &&& final(out).pieces@.take(old(out).pieces@.len() as int) == old(out).pieces@
                &&& pieces_in(
                    final(out).pieces@,
                    old(out).pieces@.len() as int,
                    base + tl(*old(out)),
                    base + tl(*final(out)),
                    *at,
                    old(chain)@.len() + 1,
                )
                &&& final(out).pieces@.len() - old(out).pieces@.len()
                    <= final(self).spent - old(self).spent
                &&& final(out).pieces@[old(out).pieces@.len() as int].range.start
                    == base + tl(*old(out))
                &&& final(out).pieces@[old(out).pieces@.len() as int].range.end
                    == base + tl(*final(out))
                &&& final(out).pieces@[old(out).pieces@.len() as int].call == *at
                &&& final(out).pieces@[old(out).pieces@.len() as int].chain@.len()
                    == old(chain)@.len() + 1
                &&& forall|i: int|
                    old(out).pieces@.len() < i < final(out).pieces@.len() ==> (
                    #[trigger] final(out).pieces@[i]).chain@.len() >= old(chain)@.len() + 2
            },
        decreases DEPTH_LIMIT - stack@.len(), 0int,
    )]
    #[expect(clippy::too_many_arguments, reason = "the contract names each of them")]
    fn expand_call(
        &mut self,
        m: &Macro,
        args: &Vec<String>,
        out: &mut Expanded,
        base: usize,
        stack: &mut Vec<Identity>,
        chain: &mut Vec<String>,
        at: &Range<usize>,
    ) -> Result<(), Stop> {
        let identity = self.resolver.identity(m);
        let stanza = stanza_of(m);
        self.guard(stack, chain, &identity, stanza.as_str())?;
        let grown = self.grown;
        let start = base + byte_len(&out.text);
        let mut inner = Expanded {
            text: String::new(),
            pieces: Vec::new(),
            findings: Vec::new(),
        };
        proof_decl! { let ghost stanza_text = stanza@; }
        chain.push(stanza);
        stack.push(identity);
        proof! {
            assert(texts(chain@) =~= texts(old(chain)@).push(stanza_text));
            assert(inner.pieces@ =~= Seq::empty());
            lemma_tree_none(texts(chain@), start as int);
        }
        let result = self.fill(m, args, &mut inner, start, stack, chain, at);
        stack.pop();
        if let Err(stop) = result {
            chain.pop();
            self.grown = grown;
            return Err(stop);
        }
        let end = start + byte_len(&inner.text);
        proof_decl! {
            let ghost pieces0 = out.pieces@;
            let ghost inner_pieces = inner.pieces@;
            let ghost text0 = out.text@;
        }
        proof! { vstd::utf8::encode_utf8_concat(out.text@, inner.text@); }
        out.text.push_str(inner.text.as_str());
        out.pieces.push(Piece {
            range: Range { start, end },
            call: Range {
                start: at.start,
                end: at.end,
            },
            chain: chain.clone(),
        });
        chain.pop();
        proof_decl! {
            let ghost pieces1 = out.pieces@;
            let ghost piece_chain = pieces1.last().chain@;
        }
        out.pieces.append(&mut inner.pieces);
        out.findings.append(&mut inner.findings);
        proof! {
            assert(out.pieces@ =~= pieces1 + inner_pieces);
            assert(out.pieces@.take(pieces0.len() as int) =~= pieces0);
            assert(texts(piece_chain) =~= texts(old(chain)@).push(stanza_text));
            lemma_tree_call(
                pieces0,
                texts(old(chain)@),
                start as int,
                pieces1.last(),
                stanza_text,
                inner_pieces,
                end as int,
            );
            assert(pieces1 + inner_pieces =~= pieces0.push(pieces1.last()) + inner_pieces);
            assert(*at == Range { start: at.start, end: at.end });
        }
        Ok(())
    }

    /// Writes what a call to `m` with `args` expands to into `out` (`m` is on
    /// top of `stack` and `chain`): an `iseval` macro's placeholder, or its
    /// substituted definition with the calls in it expanded.
    #[verus_spec(r =>
        requires
            old(self).wf(),
            old(stack)@.len() == old(chain)@.len(),
            1 <= old(stack)@.len() <= DEPTH_LIMIT,
            base + tl(*old(out)) <= old(self).search + old(self).grown,
            tree(old(out).pieces@, texts(old(chain)@), base + tl(*old(out))),
        ensures
            final(self).wf(),
            final(self).search == old(self).search,
            final(self).spent >= old(self).spent,
            final(self).grown >= old(self).grown,
            final(stack)@ == old(stack)@,
            final(chain)@ == old(chain)@,
            r is Ok ==> {
                &&& tree(final(out).pieces@, texts(old(chain)@), base + tl(*final(out)))
                &&& 0 <= tl(*final(out)) - tl(*old(out)) <= final(self).grown - old(self).grown
                &&& final(out).pieces@.len() >= old(out).pieces@.len()
                &&& final(out).pieces@.take(old(out).pieces@.len() as int) == old(out).pieces@
                &&& pieces_in(
                    final(out).pieces@,
                    old(out).pieces@.len() as int,
                    base + tl(*old(out)),
                    base + tl(*final(out)),
                    *at,
                    old(chain)@.len() + 1,
                )
                &&& final(out).pieces@.len() - old(out).pieces@.len()
                    <= final(self).spent - old(self).spent
            },
        decreases DEPTH_LIMIT - stack@.len(), 2int,
    )]
    #[expect(clippy::too_many_arguments, reason = "the contract names each of them")]
    fn fill(
        &mut self,
        m: &Macro,
        args: &Vec<String>,
        out: &mut Expanded,
        base: usize,
        stack: &mut Vec<Identity>,
        chain: &mut Vec<String>,
        at: &Range<usize>,
    ) -> Result<(), Stop> {
        let room = SIZE_LIMIT - self.grown;
        let body = if m.iseval {
            Some(iseval_text(m.name.as_str()))
        } else {
            substitute_to(
                m.definition.as_str(),
                m.args.as_slice(),
                args.as_slice(),
                room,
            )
        };
        let Some(body) = body else {
            return Err(self.resolver.too_big(chain, ""));
        };
        let size = byte_len(&body);
        if size > room {
            return Err(self.resolver.too_big(chain, ""));
        }
        self.grown += size;
        if m.iseval {
            proof! { vstd::utf8::encode_utf8_concat(out.text@, body@); }
            proof_decl! { let ghost hi0 = base + tl(*out); }
            out.text.push_str(body.as_str());
            proof! { lemma_tree_grow(out.pieces@, texts(chain@), hi0, base + tl(*out)); }
            return Ok(());
        }
        self.write(body.as_str(), out, base, stack, chain, at)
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
///
/// The proved work is `expand_with`'s; this builds the resolver the proofs
/// treat as opaque and calls it.
#[must_use]
pub fn expand(
    search: &str,
    workspace: &MacroWorkspace,
    tenant: &Tenant,
    catalogue: Catalogue<'_>,
) -> Expanded {
    expand_with(search, Resolver::new(workspace, tenant, catalogue))
}

/// Appends `search[start..end]` to the text of `out`: the map from the
/// expanded text to the search holds past it.
#[verus_spec(
    requires
        start <= end <= search.spec_bytes().len(),
        valid_utf8(search.spec_bytes()),
        is_char_boundary(search.spec_bytes(), start as int),
        is_char_boundary(search.spec_bytes(), end as int),
        map_wf(old(out).pieces@, tl(*old(out)), start as int),
        tree(old(out).pieces@, Seq::empty(), tl(*old(out))),
    ensures
        final(out).pieces == old(out).pieces,
        tl(*final(out)) == tl(*old(out)) + (end - start),
        map_wf(final(out).pieces@, tl(*final(out)), end as int),
        tree(final(out).pieces@, Seq::empty(), tl(*final(out))),
)]
fn copy_into(out: &mut Expanded, search: &str, start: usize, end: usize) {
    proof_decl! {
        let ghost ps0 = out.pieces@;
        let ghost t0 = tl(*out);
    }
    push_cut(&mut out.text, search, start, end);
    proof! {
        assert(tl(*out) == t0 + (end - start)) by {
            assert(encode_utf8(out.text@).len() == encode_utf8(out.text@).len());
        }
        lemma_map_copy(ps0, t0, start as int, end - start);
        lemma_tree_grow(ps0, Seq::empty(), t0, tl(*out));
    }
}

/// [`expand`] over a `resolver`.
///
/// Proved, whatever the macros (cycles included): the expanded text is at
/// most `SIZE_LIMIT` bytes longer than the search, there are at most
/// `CALL_LIMIT` pieces, and each piece is at most `DEPTH_LIMIT` macros deep
/// (the calls expanded, those a stop undoes too, are counted against
/// `CALL_LIMIT`, and a call is expanded only below `DEPTH_LIMIT`). A search
/// of more than half the bytes a `usize` counts is returned as it is, with a
/// finding over the whole search: it cannot be held, and no sum of the
/// expansion could be counted in it.
#[must_use]
#[verus_spec(r =>
    ensures
        tl(r) <= search.spec_bytes().len() + SIZE_LIMIT,
        map_wf(r.pieces@, tl(r), search.spec_bytes().len() as int),
        tree(r.pieces@, Seq::empty(), tl(r)),
        r.pieces@.len() <= CALL_LIMIT,
        forall|i: int|
            0 <= i < r.pieces@.len() ==> 1 <= (#[trigger] r.pieces@[i]).chain@.len()
                <= DEPTH_LIMIT,
)]
#[expect(
    clippy::too_many_lines,
    clippy::vec_init_then_push,
    reason = "the proof steps are most of the lines; Verus reads `Vec::push`, not `vec![]`"
)]
fn expand_with(search: &str, resolver: Resolver<'_>) -> Expanded {
    let size = byte_len_str(search);
    if size > usize::MAX / 2 {
        // Returned as written, and said so: the calls in it are not expanded.
        let stop = resolver.too_long();
        let mut findings = Vec::new();
        findings.push(CallFinding {
            span: Range {
                start: 0,
                end: size,
            },
            code: stop.code,
            severity: Severity::Error,
            message: stop.message,
        });
        proof! { lemma_tree_none(Seq::empty(), search.spec_bytes().len() as int); }
        return Expanded {
            text: search.to_owned(),
            pieces: Vec::new(),
            findings,
        };
    }
    proof! {
        vstd::utf8::encode_utf8_valid_utf8(search@);
        vstd::utf8::is_char_boundary_start_end_of_seq(search.spec_bytes());
    }
    proof! {
        assert(SIZE_LIMIT == 1048576) by (compute);
        assert(usize::MAX >= 0xFFFF_FFFF);
    }
    let mut expander = Expander {
        resolver,
        #[cfg(verus_keep_ghost)]
        search: size,
        spent: 0,
        grown: 0,
    };
    let mut out = Expanded {
        text: String::new(),
        pieces: Vec::new(),
        findings: Vec::new(),
    };
    let scans = calls(search);
    let mut stack: Vec<Identity> = Vec::new();
    let mut chain: Vec<String> = Vec::new();
    let mut copied = 0;
    let mut i = 0;
    proof! {
        assert(map_wf(out.pieces@, tl(out), 0int)) by {
            assert(out.pieces@ =~= Seq::<Piece>::empty());
            reveal_with_fuel(shift_of, 1);
        }
        assert(out.pieces@ =~= Seq::empty());
        lemma_tree_none(Seq::empty(), tl(out));
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= scans@.len(),
            size == search.spec_bytes().len(),
            valid_utf8(search.spec_bytes()),
            scans_ok(search.spec_bytes(), scans@),
            copied == if i == 0 { 0int } else { scan_end(scans@[i - 1]) },
            copied <= size,
            is_char_boundary(search.spec_bytes(), copied as int),
            is_char_boundary(search.spec_bytes(), size as int),
            expander.wf(),
            expander.search == size,
            stack@.len() == 0,
            chain@.len() == 0,
            tl(out) <= copied + expander.grown,
            map_wf(out.pieces@, tl(out), copied as int),
            tree(out.pieces@, Seq::empty(), tl(out)),
            out.pieces@.len() <= expander.spent,
            forall|k: int|
                0 <= k < out.pieces@.len() ==> 1 <= (#[trigger] out.pieces@[k]).chain@.len()
                    <= DEPTH_LIMIT,
        decreases scans@.len() - i,
    ))]
    while i < scans.len() {
        let scanned = &scans[i];
        let span = scanned.span();
        proof! {
            assert(scan_ok(search.spec_bytes(), scans@[i as int]));
            assert(*scanned == scans@[i as int]);
        }
        copy_into(&mut out, search, copied, span.start);
        copied = span.end;
        proof_decl! { let ghost ps0 = out.pieces@; }
        proof! { assert(texts(chain@) =~= Seq::empty()); }
        match scanned {
            Scanned::Malformed { message, .. } => {
                expander.note(
                    &mut out,
                    &span,
                    &chain,
                    code_call(),
                    Severity::Error,
                    message.as_str(),
                );
                copy_into(&mut out, search, span.start, span.end);
            }
            Scanned::Call(call) => match expander.resolve_call(call, &mut out, &span, &chain) {
                None => {
                    copy_into(&mut out, search, span.start, span.end);
                }
                Some(m) => {
                    proof_decl! { let ghost t1 = tl(out); }
                    let result = expander
                        .expand_call(m, &call.args, &mut out, 0, &mut stack, &mut chain, &span);
                    if let Ok(()) = result {
                        proof! {
                            assert(span == Range { start: span.start, end: span.end });
                            lemma_map_expand(ps0, out.pieces@, t1, tl(out), span.start, span.end);
                        }
                    }
                    if let Err(stop) = result {
                        // The outermost call stays as written.
                        out.findings.push(CallFinding {
                            span: Range {
                                start: span.start,
                                end: span.end,
                            },
                            code: stop.code,
                            severity: Severity::Error,
                            message: stop.message,
                        });
                        copy_into(&mut out, search, span.start, span.end);
                    }
                }
            },
        }
        i += 1;
    }
    copy_into(&mut out, search, copied, size);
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
    find_cycle(&edges)
}

/// The first cycle of the graph whose nodes are `0..edges.len()` and whose
/// edges leave each node `i` for the nodes of `edges[i]` (a target past the
/// last node is no node): the nodes of the cycle, from where it closes.
///
/// Proved: a cycle it returns is one, each node linked to the next and the
/// last to the first; the search ends. (That it finds one whenever there is
/// one is held by the tests, which compare it with the plain definition on
/// every graph of up to four nodes.)
#[verus_spec(r =>
    ensures
        r is Some ==> is_cycle(edges@, r.unwrap()@),
)]
fn find_cycle(edges: &Vec<Vec<usize>>) -> Option<Vec<usize>> {
    let n = edges.len();
    let mut state: Vec<u8> = vec![0u8; n];
    let mut path: Vec<usize> = Vec::new();
    let mut start = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            start <= n,
            n == edges@.len(),
            state@.len() == n,
            path@.len() == 0,
            grey_is_path(state@, path@),
        decreases n - start,
    ))]
    while start < n {
        if let Some(cycle) = walk(start, edges, &mut state, &mut path) {
            return Some(cycle);
        }
        start += 1;
    }
    None
}

/// The search from `at`, below the nodes of `path` (each linked to the
/// next, the last to `at`): the first cycle it meets, or none, the nodes
/// it reached all done.
#[verus_spec(r =>
    requires
        old(state)@.len() == edges@.len(),
        grey_is_path(old(state)@, old(path)@),
        path_linked(edges@, old(path)@),
        old(path)@.len() > 0 ==> has_edge(edges@, old(path)@.last() as int, at),
    ensures
        final(state)@.len() == old(state)@.len(),
        reached_stays(old(state)@, final(state)@),
        r is Some ==> is_cycle(edges@, r.unwrap()@),
        r is None ==> {
            &&& final(path)@ == old(path)@
            &&& grey_is_path(final(state)@, final(path)@)
        },
    decreases whites(old(state)@),
)]
#[expect(
    clippy::too_many_lines,
    reason = "the proof steps are most of the lines"
)]
fn walk(
    at: usize,
    edges: &Vec<Vec<usize>>,
    state: &mut Vec<u8>,
    path: &mut Vec<usize>,
) -> Option<Vec<usize>> {
    if at >= state.len() {
        return None;
    }
    let seen = state[at];
    if seen == 1 {
        let mut from = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                from <= path@.len(),
                forall|j: int| 0 <= j < from ==> path@[j] != at,
            decreases path@.len() - from,
        ))]
        while from < path.len() && path[from] != at {
            from += 1;
        }
        proof! {
            assert(path@.contains(at));
            assert(from < path@.len());
        }
        let mut cycle: Vec<usize> = Vec::new();
        let mut k = from;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                from <= k <= path@.len(),
                cycle@ == path@.subrange(from as int, k as int),
            decreases path@.len() - k,
        ))]
        while k < path.len() {
            cycle.push(path[k]);
            proof! { assert(cycle@ =~= path@.subrange(from as int, k as int + 1)); }
            k += 1;
        }
        proof! {
            let c = cycle@;
            assert(c =~= path@.subrange(from as int, path@.len() as int));
            assert(c[0] == path@[from as int]);
            assert(c.last() == path@.last());
            assert forall|j: int| 0 <= j < c.len() - 1 implies has_edge(edges@, c[j] as int, #[trigger] c[j + 1]) by {
                assert(c[j] == path@[from + j]);
                assert(c[j + 1] == path@[from + j + 1]);
            }
        }
        return Some(cycle);
    }
    if seen != 0 {
        return None;
    }
    proof_decl! {
        let ghost state0 = state@;
        let ghost path0 = path@;
    }
    state.set(at, 1);
    path.push(at);
    proof! {
        vstd::seq_lib::lemma_seq_contains_after_push(path0, at, at);
        assert(!path0.contains(at));
        assert(path@ =~= path0.push(at));
        assert forall|k: int| 0 <= k < state@.len() implies (state@[k] == 1) == path@.contains(k as usize) by {
            if k != at as int {
                assert(state@[k] == state0[k]);
                vstd::seq_lib::lemma_seq_contains_after_push(path0, at, k as usize);
            } else {
                assert(path@.last() == at);
            }
        }
        assert forall|k: int| 0 <= k < path@.len() - 1 implies has_edge(edges@, path@[k] as int, #[trigger] path@[k + 1]) by {
            if k < path0.len() - 1 {
                assert(path@[k] == path0[k] && path@[k + 1] == path0[k + 1]);
            } else {
                assert(path@[k] == path0.last() && path@[k + 1] == at);
            }
        }
        assert(reached_stays(state0, state@));
        assert(state0[at as int] == 0);
        assert(whites(state@) < whites(state0)) by {
            lemma_whites(state0, state@);
        }
    }
    let mut j = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            j <= edges@[at as int]@.len(),
            at < edges@.len(),
            state@.len() == edges@.len(),
            path@ == path0.push(at),
            !path0.contains(at),
            grey_is_path(state@, path@),
            path_linked(edges@, path@),
            reached_stays(state0, state@),
            state@[at as int] == 1,
            state0[at as int] == 0,
            state0 == old(state)@,
            whites(state@) < whites(state0),
        decreases edges@[at as int]@.len() - j,
    ))]
    while j < edges[at].len() {
        let next = edges[at][j];
        proof! { assert(edges@[at as int]@[j as int] == next); }
        proof_decl! { let ghost before = state@; }
        let found = walk(next, edges, state, path);
        proof! {
            lemma_reached_trans(state0, before, state@);
            lemma_whites(state0, state@);
            assert(state0[at as int] == 0 && state@[at as int] != 0);
            assert(whites(state@) < whites(state0));
        }
        if found.is_some() {
            proof! { assert(reached_stays(state0, state@)); assert(state@.len() == state0.len()); }
            return found;
        }
        j += 1;
    }
    path.pop();
    state.set(at, 2);
    proof! {
        assert(path@ =~= path0);
        assert forall|k: int| 0 <= k < state@.len() implies (state@[k] == 1) == path@.contains(k as usize) by {
            if k != at as int {
                vstd::seq_lib::lemma_seq_contains_after_push(path0, at, k as usize);
            }
        }
        assert(reached_stays(state0, state@));
    }
    None
}

#[cfg(test)]
mod tests;

/// How deep an expansion may nest: a call nested deeper is
/// `splunk_macro_depth`.
#[verus_verify]
pub const DEPTH_LIMIT: usize = 16;

/// How many calls the expansion of one search may expand, counting those a
/// stop undoes: past it, the outermost call being expanded stops with
/// `splunk_macro_depth`. Keeps a fan-out (each macro calling the next many
/// times) from growing exponentially within [`DEPTH_LIMIT`].
#[verus_verify]
pub const CALL_LIMIT: usize = 10_000;

/// How many bytes the expansion of one search may add to it: past it, the
/// outermost call being expanded stops with `splunk_macro_depth`.
#[verus_verify]
pub const SIZE_LIMIT: usize = 1 << 20;

// The contract: what the code above is proved against. Ghost only, erased from a normal build.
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
    &&& forall|i: int|
        0 <= i && i + 1 < v.len() ==> scan_end(#[trigger] v[i]) <= scan_start(v[i + 1])
}

/// Every scan ends at or before `at`.
pub open spec fn ends_by(v: Seq<Scanned>, at: int) -> bool {
    forall|i: int| 0 <= i < v.len() ==> scan_end(#[trigger] v[i]) <= at
}

/// The first place at or after `from` where `needle` occurs.
pub open spec fn next_of(bytes: Seq<u8>, needle: Seq<u8>, from: int) -> Option<int>
    decreases bytes.len() - from,
{
    if from >= bytes.len() {
        None
    } else if occurs_at(bytes, needle, from) {
        Some(from)
    } else {
        next_of(bytes, needle, from + 1)
    }
}

/// `next_of` is the leftmost occurrence.
proof fn lemma_next_of(bytes: Seq<u8>, needle: Seq<u8>, from: int, found: Option<int>)
    requires
        0 <= from,
        needle.len() > 0,
        match found {
            Some(k) => from <= k && occurs_at(bytes, needle, k) && forall|j: int|
                from <= j < k ==> !#[trigger] occurs_at(bytes, needle, j),
            None => forall|j: int| from <= j ==> !#[trigger] occurs_at(bytes, needle, j),
        },
    ensures
        next_of(bytes, needle, from) == found,
    decreases bytes.len() - from,
{
    if from < bytes.len() && !occurs_at(bytes, needle, from) {
        lemma_next_of(bytes, needle, from + 1, found);
    }
}

/// How many bytes are left from `at`, none past the end (an escape at the end
/// steps over it).
pub open spec fn left(bytes: Seq<u8>, at: int) -> int {
    if at < bytes.len() {
        bytes.len() - at
    } else {
        0
    }
}

/// The backtick that closes a call, read from `at` (`quoted`: inside a
/// double-quoted argument): the first outside quotes, a backslash escaping the
/// byte after it.
pub open spec fn closing_from(bytes: Seq<u8>, at: int, quoted: bool) -> Option<int>
    decreases left(bytes, at),
{
    if at < 0 || at >= bytes.len() {
        None
    } else if bytes[at] == 92u8 {
        closing_from(bytes, at + 2, quoted)
    } else if bytes[at] == 34u8 {
        closing_from(bytes, at + 1, !quoted)
    } else if bytes[at] == 96u8 && !quoted {
        Some(at)
    } else {
        closing_from(bytes, at + 1, quoted)
    }
}

/// Where the reference scan places something: its first byte, one past its
/// last, and whether a backtick closes it as a call's.
pub type Placed = (int, int, bool);

/// The reference scan of `calls`, from `at` (`quoted`: inside a double-quoted
/// value). A backslash escapes the byte after it; three backticks outside a
/// quoted value open a comment, to the next three or the end; any other
/// backtick there opens a call, to its closing one (`closing_from`), else, not
/// closed as a call, to the next backtick of any kind, else to the end.
pub open spec fn calls_from(bytes: Seq<u8>, at: int, quoted: bool) -> Seq<Placed>
    decreases left(bytes, at),
{
    if at < 0 || at >= bytes.len() {
        Seq::empty()
    } else if bytes[at] == 92u8 {
        calls_from(bytes, at + 2, quoted)
    } else if bytes[at] == 34u8 {
        calls_from(bytes, at + 1, !quoted)
    } else if bytes[at] != 96u8 || quoted {
        calls_from(bytes, at + 1, quoted)
    } else if at + 2 < bytes.len() && bytes[at + 1] == 96u8 && bytes[at + 2] == 96u8 {
        match next_of(bytes, seq![96u8, 96u8, 96u8], at + 3) {
            Some(end) if end > at => calls_from(bytes, end + 3, quoted),
            _ => Seq::empty(),
        }
    } else {
        match closing_from(bytes, at + 1, false) {
            Some(close) if close > at => seq![(at, close + 1, true)] + calls_from(
                bytes,
                close + 1,
                quoted,
            ),
            _ => match next_of(bytes, seq![96u8], at + 1) {
                Some(close) if close > at => seq![(at, close + 1, false)] + calls_from(
                    bytes,
                    close + 1,
                    quoted,
                ),
                _ => seq![(at, bytes.len() as int, false)],
            },
        }
    }
}

/// What `read_call` reads in the bytes between a call's backticks: the white
/// space before the name, the name and the arguments, or nothing.
pub uninterp spec fn read_of(inner: Seq<u8>) -> Option<(int, Seq<char>, Seq<Seq<char>>)>;

/// The strings as char sequences.
pub open spec fn texts(v: Seq<String>) -> Seq<Seq<char>> {
    Seq::new(v.len(), |i: int| v[i]@)
}

/// `s` is what the reference scan placed at `p`: a call when a backtick closes
/// it and `read_call` reads one there, with that name and those arguments,
/// its name span holding the name and nothing else; malformed otherwise.
pub open spec fn scan_is(bytes: Seq<u8>, s: Scanned, p: Placed) -> bool {
    &&& scan_start(s) == p.0
    &&& scan_end(s) == p.1
    &&& match s {
        Scanned::Call(call) => p.2 && read_of(bytes.subrange(p.0 + 1, p.1 - 1)) == Some(
            (call.name_span.start - p.0 - 1, call.name@, texts(call.args@)),
        ) && call.name_span.end == call.name_span.start + encode_utf8(call.name@).len(),
        Scanned::Malformed { .. } => p.2 ==> read_of(bytes.subrange(p.0 + 1, p.1 - 1)) is None,
    }
}

/// The scans are the reference's, one for one and in order.
pub open spec fn scans_are(bytes: Seq<u8>, v: Seq<Scanned>, placed: Seq<Placed>) -> bool {
    &&& v.len() == placed.len()
    &&& forall|i: int| 0 <= i < v.len() ==> scan_is(bytes, #[trigger] v[i], placed[i])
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

/// The bytes of an expanded text.
pub open spec fn tl(e: Expanded) -> int {
    encode_utf8(e.text@).len() as int
}

impl Expander<'_> {
    /// The budgets hold, and `search`'s length leaves room for every sum the
    /// expansion makes: positions in the expanded text are at most
    /// `search + grown`.
    spec fn wf(self) -> bool {
        &&& self.spent <= CALL_LIMIT
        &&& self.grown <= SIZE_LIMIT
        &&& self.search + 2 * SIZE_LIMIT <= usize::MAX
    }
}

/// A piece a call at `at` wrote into the text from `lo` to `hi`, at least
/// `depth` macros deep (and at most [`DEPTH_LIMIT`]).
pub open spec fn piece_in(p: Piece, lo: int, hi: int, at: Range<usize>, depth: nat) -> bool {
    &&& lo <= p.range.start <= p.range.end <= hi
    &&& p.call == at
    &&& depth <= p.chain@.len() <= DEPTH_LIMIT
}

/// Every piece of `ps` from `from` on is `piece_in`.
pub open spec fn pieces_in(
    ps: Seq<Piece>,
    from: int,
    lo: int,
    hi: int,
    at: Range<usize>,
    depth: nat,
) -> bool {
    forall|i: int| from <= i < ps.len() ==> piece_in(#[trigger] ps[i], lo, hi, at, depth)
}

/// Pieces already `piece_in` a text stay so when the text grows, and pieces
/// added in the grown part join them.
proof fn lemma_pieces_extend(
    ps1: Seq<Piece>,
    ps2: Seq<Piece>,
    from: int,
    lo: int,
    hi1: int,
    hi2: int,
    at: Range<usize>,
    depth: nat,
    lo2: int,
)
    requires
        0 <= from <= ps1.len() <= ps2.len(),
        ps2.take(ps1.len() as int) == ps1,
        pieces_in(ps1, from, lo, hi1, at, depth),
        pieces_in(ps2, ps1.len() as int, lo2, hi2, at, depth),
        lo <= lo2,
        hi1 <= hi2,
    ensures
        pieces_in(ps2, from, lo, hi2, at, depth),
{
    assert forall|i: int| from <= i < ps2.len() implies piece_in(
        #[trigger] ps2[i],
        lo,
        hi2,
        at,
        depth,
    ) by {
        if i < ps1.len() {
            assert(ps2[i] == ps1[i]);
        }
    }
}

/// A piece of the outermost call: one macro deep.
pub open spec fn is_outer(p: Piece) -> bool {
    p.chain@.len() == 1
}

/// How much longer an outermost piece's text is than the call it replaces.
pub open spec fn growth(p: Piece) -> int {
    (p.range.end - p.range.start) - (p.call.end - p.call.start)
}

/// The growth of the outermost pieces of `ps`, one by one: how far the text
/// after them is from the same bytes of the search.
pub open spec fn shift_of(ps: Seq<Piece>) -> int
    decreases ps.len(),
{
    if ps.len() == 0 {
        0
    } else {
        shift_of(ps.drop_last()) + if is_outer(ps.last()) {
            growth(ps.last())
        } else {
            0
        }
    }
}

/// Each piece lies in the text (`len` bytes) and its call in the search (`n`
/// bytes), and is at most `DEPTH_LIMIT` macros deep.
pub open spec fn pieces_bounded(ps: Seq<Piece>, len: int, n: int) -> bool {
    forall|i: int|
        0 <= i < ps.len() ==> {
            let p = #[trigger] ps[i];
            &&& 0 <= p.range.start <= p.range.end <= len
            &&& 0 <= p.call.start <= p.call.end <= n
            &&& 1 <= p.chain@.len() <= DEPTH_LIMIT
        }
}

/// An outermost piece starts where its call starts, moved by the growth of
/// the outermost pieces before it.
pub open spec fn pieces_aligned(ps: Seq<Piece>) -> bool {
    forall|i: int|
        0 <= i < ps.len() && is_outer(#[trigger] ps[i]) ==> ps[i].range.start == ps[i].call.start
            + shift_of(ps.take(i))
}

/// The outermost pieces and their calls are in order and do not overlap.
pub open spec fn pieces_ordered(ps: Seq<Piece>) -> bool {
    forall|i: int, j: int|
        0 <= i < j < ps.len() && is_outer(#[trigger] ps[i]) && is_outer(#[trigger] ps[j])
            ==> ps[i].range.end <= ps[j].range.start && ps[i].call.end <= ps[j].call.start
}

/// A piece inside an expansion lies in an outermost piece before it, which
/// is of the same call.
pub open spec fn pieces_nested(ps: Seq<Piece>) -> bool {
    forall|j: int|
        0 <= j < ps.len() && !is_outer(#[trigger] ps[j]) ==> exists|i: int|
            0 <= i < j && is_outer(#[trigger] ps[i]) && ps[i].range.start <= ps[j].range.start
                && ps[j].range.end <= ps[i].range.end && ps[i].call == ps[j].call
}

/// The pieces of an expansion of a search of `n` bytes into a text of `len`:
/// what `source_offset` reads.
pub open spec fn map_wf(ps: Seq<Piece>, len: int, n: int) -> bool {
    &&& pieces_bounded(ps, len, n)
    &&& pieces_aligned(ps)
    &&& pieces_ordered(ps)
    &&& pieces_nested(ps)
    &&& len == n + shift_of(ps)
}

/// The growth of `ps` and then one more piece.
proof fn lemma_shift_push(ps: Seq<Piece>, p: Piece)
    ensures
        shift_of(ps.push(p)) == shift_of(ps) + if is_outer(p) {
            growth(p)
        } else {
            0
        },
{
    assert(ps.push(p).drop_last() =~= ps);
}

/// Pieces that are not outermost add no growth.
proof fn lemma_shift_inner(ps: Seq<Piece>, ns: Seq<Piece>)
    requires
        forall|i: int| 0 <= i < ns.len() ==> !is_outer(#[trigger] ns[i]),
    ensures
        shift_of(ps + ns) == shift_of(ps),
    decreases ns.len(),
{
    if ns.len() > 0 {
        let rest = ns.drop_last();
        assert((ps + ns).drop_last() =~= ps + rest);
        assert forall|i: int| 0 <= i < rest.len() implies !is_outer(#[trigger] rest[i]) by {
            assert(rest[i] == ns[i]);
        }
        lemma_shift_inner(ps, rest);
        assert((ps + ns).last() == ns.last());
    }
}

/// Bytes copied from the search to the text, as they are, keep the map.
proof fn lemma_map_copy(ps: Seq<Piece>, len: int, n: int, d: int)
    requires
        map_wf(ps, len, n),
        d >= 0,
    ensures
        map_wf(ps, len + d, n + d),
{
}

/// `ps2` is `ps` and then a macro's outermost piece, from `len` to `len2`,
/// taking the place of the call `start..end`, and the pieces in it.
pub open spec fn expansion_step(
    ps: Seq<Piece>,
    ps2: Seq<Piece>,
    len: int,
    len2: int,
    start: usize,
    end: usize,
) -> bool {
    &&& 0 <= start <= end
    &&& len <= len2
    &&& ps2.len() > ps.len()
    &&& ps2.take(ps.len() as int) == ps
    &&& ps2[ps.len() as int].range.start == len
    &&& ps2[ps.len() as int].range.end == len2
    &&& ps2[ps.len() as int].call == (Range { start, end })
    &&& ps2[ps.len() as int].chain@.len() == 1
    &&& forall|i: int|
        ps.len() < i < ps2.len() ==> {
            &&& (#[trigger] ps2[i]).chain@.len() >= 2
            &&& ps2[i].chain@.len() <= DEPTH_LIMIT
            &&& len <= ps2[i].range.start <= ps2[i].range.end <= len2
            &&& ps2[i].call == ps2[ps.len() as int].call
        }
}

proof fn lemma_step_prefix(ps: Seq<Piece>, ps2: Seq<Piece>, len: int, len2: int, s: usize, e: usize)
    requires
        expansion_step(ps, ps2, len, len2, s, e),
    ensures
        forall|i: int| 0 <= i < ps.len() ==> ps2[i] == ps[i],
        forall|i: int| 0 <= i <= ps.len() ==> ps2.take(i) =~= ps.take(i),
        ps2.take(ps.len() as int) =~= ps,
{
    assert forall|i: int| 0 <= i < ps.len() implies ps2[i] == ps[i] by {
        assert(ps2.take(ps.len() as int)[i] == ps[i]);
    }
    assert forall|i: int| 0 <= i <= ps.len() implies ps2.take(i) =~= ps.take(i) by {
        assert(ps2.take(i) =~= ps2.take(ps.len() as int).take(i));
    }
}

proof fn lemma_step_shift(ps: Seq<Piece>, ps2: Seq<Piece>, len: int, len2: int, s: usize, e: usize)
    requires
        expansion_step(ps, ps2, len, len2, s, e),
    ensures
        shift_of(ps2) == shift_of(ps) + (len2 - len) - (e - s),
{
    lemma_step_prefix(ps, ps2, len, len2, s, e);
    let l = ps.len() as int;
    let p = ps2[l];
    assert(ps2.take(l + 1) =~= ps.push(p));
    lemma_shift_push(ps, p);
    assert(ps2 =~= ps.push(p) + ps2.skip(l + 1));
    assert forall|i: int| 0 <= i < ps2.skip(l + 1).len() implies !is_outer(
        #[trigger] ps2.skip(l + 1)[i],
    ) by {
        assert(ps2.skip(l + 1)[i] == ps2[l + 1 + i]);
    }
    lemma_shift_inner(ps.push(p), ps2.skip(l + 1));
}

proof fn lemma_step_bounded(
    ps: Seq<Piece>,
    ps2: Seq<Piece>,
    len: int,
    len2: int,
    s: usize,
    e: usize,
)
    requires
        expansion_step(ps, ps2, len, len2, s, e),
        pieces_bounded(ps, len, s as int),
    ensures
        pieces_bounded(ps2, len2, e as int),
{
    lemma_step_prefix(ps, ps2, len, len2, s, e);
    assert forall|i: int| 0 <= i < ps2.len() implies {
        let q = #[trigger] ps2[i];
        &&& 0 <= q.range.start <= q.range.end <= len2
        &&& 0 <= q.call.start <= q.call.end <= e
        &&& 1 <= q.chain@.len() <= DEPTH_LIMIT
    } by {
        if i < ps.len() {
            assert(ps2[i] == ps[i]);
        }
    }
}

proof fn lemma_step_aligned(
    ps: Seq<Piece>,
    ps2: Seq<Piece>,
    len: int,
    len2: int,
    s: usize,
    e: usize,
)
    requires
        expansion_step(ps, ps2, len, len2, s, e),
        pieces_aligned(ps),
        len == s as int + shift_of(ps),
    ensures
        pieces_aligned(ps2),
{
    lemma_step_prefix(ps, ps2, len, len2, s, e);
    assert forall|i: int|
        0 <= i < ps2.len() && is_outer(#[trigger] ps2[i]) implies ps2[i].range.start
        == ps2[i].call.start + shift_of(ps2.take(i)) by {
        if i < ps.len() {
            assert(ps2[i] == ps[i]);
        } else if i > ps.len() {
            assert(false);
        }
    }
}

proof fn lemma_step_ordered(
    ps: Seq<Piece>,
    ps2: Seq<Piece>,
    len: int,
    len2: int,
    s: usize,
    e: usize,
)
    requires
        expansion_step(ps, ps2, len, len2, s, e),
        pieces_ordered(ps),
        pieces_bounded(ps, len, s as int),
    ensures
        pieces_ordered(ps2),
{
    lemma_step_prefix(ps, ps2, len, len2, s, e);
    assert forall|i: int, j: int|
        0 <= i < j < ps2.len() && is_outer(#[trigger] ps2[i]) && is_outer(
            #[trigger] ps2[j],
        ) implies ps2[i].range.end <= ps2[j].range.start && ps2[i].call.end
        <= ps2[j].call.start by {
        if j > ps.len() {
            assert(false);
        } else {
            assert(ps2[i] == ps[i]);
            if j < ps.len() {
                assert(ps2[j] == ps[j]);
            }
        }
    }
}

proof fn lemma_step_nested(ps: Seq<Piece>, ps2: Seq<Piece>, len: int, len2: int, s: usize, e: usize)
    requires
        expansion_step(ps, ps2, len, len2, s, e),
        pieces_nested(ps),
    ensures
        pieces_nested(ps2),
{
    lemma_step_prefix(ps, ps2, len, len2, s, e);
    let l = ps.len() as int;
    assert forall|j: int| 0 <= j < ps2.len() && !is_outer(#[trigger] ps2[j]) implies exists|i: int|
        0 <= i < j && is_outer(#[trigger] ps2[i]) && ps2[i].range.start <= ps2[j].range.start
            && ps2[j].range.end <= ps2[i].range.end && ps2[i].call == ps2[j].call by {
        if j < l {
            assert(ps2[j] == ps[j]);
            let i = choose|i: int|
                0 <= i < j && is_outer(#[trigger] ps[i]) && ps[i].range.start <= ps[j].range.start
                    && ps[j].range.end <= ps[i].range.end && ps[i].call == ps[j].call;
            assert(ps2[i] == ps[i]);
        } else if j > l {
            assert(0 <= l < j && is_outer(ps2[l]));
        } else {
            assert(false);
        }
    }
}

/// A macro's piece and the pieces in it, taking the place of a call.
proof fn lemma_map_expand(
    ps: Seq<Piece>,
    ps2: Seq<Piece>,
    len: int,
    len2: int,
    start: usize,
    end: usize,
)
    requires
        map_wf(ps, len, start as int),
        expansion_step(ps, ps2, len, len2, start, end),
    ensures
        map_wf(ps2, len2, end as int),
{
    lemma_step_shift(ps, ps2, len, len2, start, end);
    lemma_step_bounded(ps, ps2, len, len2, start, end);
    lemma_step_aligned(ps, ps2, len, len2, start, end);
    lemma_step_ordered(ps, ps2, len, len2, start, end);
    lemma_step_nested(ps, ps2, len, len2, start, end);
}

/// The search's length is the text's less the growth.
proof fn lemma_map_n(ps: Seq<Piece>, len: int, n: int)
    requires
        map_wf(ps, len, n),
    ensures
        n == len - shift_of(ps),
{
}

/// The piece `p` holds the byte `at` of the text.
pub open spec fn held(p: Piece, at: int) -> bool {
    p.range.start <= at && at < p.range.end
}

/// The bytes of the text a piece holds.
pub open spec fn piece_len(p: Piece) -> int {
    p.range.end - p.range.start
}

/// The growth of the outermost pieces of `ps` that end by `at`.
pub open spec fn shift_upto(ps: Seq<Piece>, at: int) -> int
    decreases ps.len(),
{
    if ps.len() == 0 {
        0
    } else {
        shift_upto(ps.drop_last(), at) + if is_outer(ps.last()) && ps.last().range.end <= at {
            growth(ps.last())
        } else {
            0
        }
    }
}

/// The outermost pieces of `ps` before `k` end by `at` and those from `k`
/// on end after it: the growth up to `at` is that of the first `k`.
proof fn lemma_shift_upto(ps: Seq<Piece>, k: int, at: int)
    requires
        0 <= k <= ps.len(),
        forall|j: int| 0 <= j < k && is_outer(#[trigger] ps[j]) ==> ps[j].range.end <= at,
        forall|j: int| k <= j < ps.len() && is_outer(#[trigger] ps[j]) ==> ps[j].range.end > at,
    ensures
        shift_upto(ps, at) == shift_of(ps.take(k)),
    decreases ps.len(),
{
    if ps.len() > 0 {
        let rest = ps.drop_last();
        let l = ps.len() - 1;
        assert(ps.last() == ps[l]);
        if k == ps.len() {
            assert(ps.take(k) =~= ps);
            assert forall|j: int|
                0 <= j < l && is_outer(#[trigger] rest[j]) implies rest[j].range.end <= at by {
                assert(rest[j] == ps[j]);
            }
            lemma_shift_upto(rest, l, at);
            assert(rest.take(l) =~= rest);
        } else {
            assert forall|j: int|
                0 <= j < k && is_outer(#[trigger] rest[j]) implies rest[j].range.end <= at by {
                assert(rest[j] == ps[j]);
            }
            assert forall|j: int|
                k <= j < rest.len() && is_outer(#[trigger] rest[j]) implies rest[j].range.end
                > at by {
                assert(rest[j] == ps[j]);
            }
            lemma_shift_upto(rest, k, at);
            assert(rest.take(k) =~= ps.take(k));
        }
    }
}

/// The walk of `source_offset` is at the outermost piece `i`, which starts
/// after `at`: what it returns is `at` less the growth before it.
proof fn lemma_walk_before(
    ps: Seq<Piece>,
    len: int,
    n: int,
    i: int,
    at: int,
    ain: usize,
    aout: usize,
)
    requires
        0 <= i < ps.len(),
        n <= usize::MAX && map_wf(ps, len, n),
        is_outer(ps[i]),
        at < ps[i].range.start,
        ain <= at,
        ain as int - aout as int == shift_of(ps.take(i)),
        forall|j: int| 0 <= j < i && is_outer(#[trigger] ps[j]) ==> ps[j].range.end <= at,
    ensures
        at - ain + aout < ps[i].call.start <= n,
        (at - ain) as int + aout as int == at - shift_upto(ps, at),
        forall|k: int| 0 <= k < ps.len() && is_outer(#[trigger] ps[k]) ==> !held(ps[k], at),
{
    assert(ps[i].range.start == ps[i].call.start + shift_of(ps.take(i)));
    assert forall|j: int| i <= j < ps.len() && is_outer(#[trigger] ps[j]) implies ps[j].range.end
        > at by {
        if j > i {
            assert(ps[i].range.end <= ps[j].range.start);
        }
    }
    lemma_shift_upto(ps, i, at);
    assert forall|k: int| 0 <= k < ps.len() && is_outer(#[trigger] ps[k]) implies !held(
        ps[k],
        at,
    ) by {
        if k > i {
            assert(ps[i].range.end <= ps[k].range.start);
        }
    }
}

/// The walk is at the outermost piece `i`, which holds `at`.
proof fn lemma_walk_inside(ps: Seq<Piece>, len: int, n: int, i: int, at: int)
    requires
        0 <= i < ps.len(),
        n <= usize::MAX && map_wf(ps, len, n),
        is_outer(ps[i]),
        held(ps[i], at),
        forall|j: int| 0 <= j < i && is_outer(#[trigger] ps[j]) ==> ps[j].range.end <= at,
    ensures
        ps[i].call.start <= n,
        forall|k: int|
            0 <= k < ps.len() && is_outer(#[trigger] ps[k]) && held(ps[k], at) ==> k == i,
        forall|j: int| 0 <= j < i && is_outer(#[trigger] ps[j]) ==> ps[j].range.end <= at,
{
    assert forall|k: int|
        0 <= k < ps.len() && is_outer(#[trigger] ps[k]) && held(ps[k], at) implies k == i by {
        if k > i {
            assert(ps[i].range.end <= ps[k].range.start);
        }
    }
}

/// The walk passes the outermost piece `i`, which ends by `at`.
proof fn lemma_walk_past(ps: Seq<Piece>, len: int, n: int, i: int, ain: usize, aout: usize)
    requires
        0 <= i < ps.len(),
        n <= usize::MAX && map_wf(ps, len, n),
        is_outer(ps[i]),
        ain as int - aout as int == shift_of(ps.take(i)),
    ensures
        ps[i].range.end as int - ps[i].call.end as int == shift_of(ps.take(i + 1)),
{
    assert(ps[i].range.start == ps[i].call.start + shift_of(ps.take(i)));
    assert(ps.take(i + 1) =~= ps.take(i).push(ps[i]));
    lemma_shift_push(ps.take(i), ps[i]);
}

/// The walk passes a piece that is not outermost: no growth.
proof fn lemma_walk_inner(ps: Seq<Piece>, i: int)
    requires
        0 <= i < ps.len(),
        !is_outer(ps[i]),
    ensures
        shift_of(ps.take(i + 1)) == shift_of(ps.take(i)),
{
    assert(ps.take(i + 1) =~= ps.take(i).push(ps[i]));
    lemma_shift_push(ps.take(i), ps[i]);
}

/// The walk passed every outermost piece, and each ends by `at`.
proof fn lemma_walk_end(ps: Seq<Piece>, len: int, n: int, at: int, ain: usize, aout: usize)
    requires
        n <= usize::MAX && map_wf(ps, len, n),
        ain as int - aout as int == shift_of(ps.take(ps.len() as int)),
        forall|j: int| 0 <= j < ps.len() && is_outer(#[trigger] ps[j]) ==> ps[j].range.end <= at,
    ensures
        (at - ain) as int + aout as int == at - shift_upto(ps, at),
        at <= len ==> at - ain + aout <= n,
{
    assert(ps.take(ps.len() as int) =~= ps);
    lemma_shift_upto(ps, ps.len() as int, at);
}

/// A piece that holds `at`, whatever its depth, is in an outermost piece that
/// holds it, of the same call: `piece_at` and `source_offset` agree, the
/// offset being that call's start.
proof fn lemma_piece_in_outer(ps: Seq<Piece>, len: int, n: int, i: int, at: int)
    requires
        map_wf(ps, len, n),
        0 <= i < ps.len(),
        held(ps[i], at),
    ensures
        exists|k: int|
            0 <= k < ps.len() && is_outer(#[trigger] ps[k]) && held(ps[k], at) && ps[k].call
                == ps[i].call,
{
    if is_outer(ps[i]) {
        assert(is_outer(ps[i]) && held(ps[i], at) && ps[i].call == ps[i].call);
    } else {
        let k = choose|k: int|
            0 <= k < i && is_outer(#[trigger] ps[k]) && ps[k].range.start <= ps[i].range.start
                && ps[i].range.end <= ps[k].range.end && ps[k].call == ps[i].call;
        assert(0 <= k < ps.len() && is_outer(ps[k]) && held(ps[k], at) && ps[k].call == ps[i].call);
    }
}

/// No outermost piece holds the byte `at`.
pub open spec fn outside(ps: Seq<Piece>, at: int) -> bool {
    forall|k: int| 0 <= k < ps.len() && is_outer(#[trigger] ps[k]) ==> !held(ps[k], at)
}

/// The piece `p` holds the byte `start` and every one after it up to `end`.
pub open spec fn covers(p: Piece, start: int, end: int) -> bool {
    held(p, start) && end <= p.range.end
}

/// No outermost piece has a byte in `start..end`, or lies between two of them.
pub open spec fn apart(ps: Seq<Piece>, start: int, end: int) -> bool {
    forall|k: int|
        0 <= k < ps.len() && is_outer(#[trigger] ps[k]) ==> !held(ps[k], start) && (ps[k].range.end
            <= start || end <= ps[k].range.start)
}

/// The first outermost piece from `k` on that ends after `at`, or how many
/// pieces there are.
proof fn lemma_first_after(ps: Seq<Piece>, k: int, at: int) -> (i: int)
    requires
        0 <= k <= ps.len(),
        forall|j: int| 0 <= j < k && is_outer(#[trigger] ps[j]) ==> ps[j].range.end <= at,
    ensures
        k <= i <= ps.len(),
        forall|j: int| 0 <= j < i && is_outer(#[trigger] ps[j]) ==> ps[j].range.end <= at,
        i < ps.len() ==> is_outer(ps[i]) && ps[i].range.end > at,
    decreases ps.len() - k,
{
    if k == ps.len() || (is_outer(ps[k]) && ps[k].range.end > at) {
        k
    } else {
        lemma_first_after(ps, k + 1, at)
    }
}

/// A byte outside every piece, `i` the first outermost piece that ends after
/// it: how far it moved, and that it is before the call of `i`.
proof fn lemma_moved(ps: Seq<Piece>, len: int, n: int, i: int, at: int)
    requires
        map_wf(ps, len, n),
        0 <= at <= len,
        outside(ps, at),
        0 <= i <= ps.len(),
        forall|j: int| 0 <= j < i && is_outer(#[trigger] ps[j]) ==> ps[j].range.end <= at,
        i < ps.len() ==> is_outer(ps[i]) && ps[i].range.end > at,
    ensures
        shift_upto(ps, at) == shift_of(ps.take(i)),
        i < ps.len() ==> at - shift_upto(ps, at) < ps[i].call.start,
        i == ps.len() ==> at - shift_upto(ps, at) == at - len + n,
{
    assert forall|j: int| i <= j < ps.len() && is_outer(#[trigger] ps[j]) implies ps[j].range.end
        > at by {
        if j > i {
            assert(ps[i].range.end <= ps[j].range.start);
        }
    }
    lemma_shift_upto(ps, i, at);
    if i < ps.len() {
        assert(!held(ps[i], at));
        assert(ps[i].range.start == ps[i].call.start + shift_of(ps.take(i)));
    } else {
        assert(ps.take(i) =~= ps);
    }
}

/// What comes after the outermost piece `k` is after its call in the search.
proof fn lemma_after_call(ps: Seq<Piece>, len: int, n: int, k: int, i: int, at: int)
    requires
        pieces_bounded(ps, len, n),
        pieces_aligned(ps),
        pieces_ordered(ps),
        0 <= k < i <= ps.len(),
        is_outer(ps[k]),
        forall|j: int| 0 <= j < i && is_outer(#[trigger] ps[j]) ==> ps[j].range.end <= at,
    ensures
        at - shift_of(ps.take(i)) >= ps[k].call.end,
    decreases i,
{
    let j = i - 1;
    assert(ps.take(i) =~= ps.take(j).push(ps[j]));
    lemma_shift_push(ps.take(j), ps[j]);
    if is_outer(ps[j]) {
        assert(ps[j].range.start == ps[j].call.start + shift_of(ps.take(j)));
        assert(ps[j].range.end <= at);
        if k < j {
            assert(ps[k].call.end <= ps[j].call.start);
        }
    } else {
        lemma_after_call(ps, len, n, k, j, at);
    }
}

/// One outermost piece at most holds a byte.
proof fn lemma_one_outer(ps: Seq<Piece>, len: int, n: int, at: int)
    requires
        map_wf(ps, len, n),
    ensures
        forall|i: int, j: int|
            0 <= i < ps.len() && 0 <= j < ps.len() && is_outer(#[trigger] ps[i]) && is_outer(
                #[trigger] ps[j],
            ) && held(ps[i], at) && held(ps[j], at) ==> i == j,
{
    assert forall|i: int, j: int|
        0 <= i < ps.len() && 0 <= j < ps.len() && is_outer(#[trigger] ps[i]) && is_outer(
            #[trigger] ps[j],
        ) && held(ps[i], at) && held(ps[j], at) implies i == j by {
        if i < j {
            assert(ps[i].range.end <= ps[j].range.start);
        } else if j < i {
            assert(ps[j].range.end <= ps[i].range.start);
        }
    }
}

/// The two ends of a range, `a` its first byte and `b` its last, keep their
/// order in the search, and stay in it.
proof fn lemma_range(ps: Seq<Piece>, len: int, n: int, a: int, b: int)
    requires
        n <= usize::MAX && map_wf(ps, len, n),
        0 <= a <= b <= len,
    ensures
        outside(ps, b) ==> b - shift_upto(ps, b) <= n,
        outside(ps, b) && b < len ==> b - shift_upto(ps, b) < n,
        outside(ps, a) && outside(ps, b) ==> a - shift_upto(ps, a) <= b - shift_upto(ps, b),
        forall|p: int|
            0 <= p < ps.len() && is_outer(#[trigger] ps[p]) && held(ps[p], a) && outside(ps, b)
                ==> ps[p].call.start <= b - shift_upto(ps, b),
        forall|q: int|
            0 <= q < ps.len() && is_outer(#[trigger] ps[q]) && held(ps[q], b) && outside(ps, a)
                ==> a - shift_upto(ps, a) <= ps[q].call.end,
        forall|p: int, q: int|
            0 <= p < ps.len() && 0 <= q < ps.len() && is_outer(#[trigger] ps[p]) && is_outer(
                #[trigger] ps[q],
            ) && held(ps[p], a) && held(ps[q], b) ==> ps[p].call.start <= ps[q].call.end,
{
    let i = lemma_first_after(ps, 0, a);
    let j = lemma_first_after(ps, 0, b);
    if outside(ps, b) {
        lemma_moved(ps, len, n, j, b);
    }
    if outside(ps, a) {
        lemma_moved(ps, len, n, i, a);
        if outside(ps, b) && i < j {
            lemma_after_call(ps, len, n, i, j, b);
        }
        if i > j {
            assert(ps[j].range.end <= a);
        }
    }
    assert forall|p: int|
        0 <= p < ps.len() && is_outer(#[trigger] ps[p]) && held(ps[p], a) && outside(
            ps,
            b,
        ) implies ps[p].call.start <= b - shift_upto(ps, b) by {
        assert(!held(ps[p], b));
        if p >= j {
            if p > j {
                assert(ps[j].range.end <= ps[p].range.start);
            }
            assert(false);
        }
        lemma_after_call(ps, len, n, p, j, b);
    }
    assert forall|q: int|
        0 <= q < ps.len() && is_outer(#[trigger] ps[q]) && held(ps[q], b) && outside(
            ps,
            a,
        ) implies a - shift_upto(ps, a) <= ps[q].call.end by {
        assert(i <= q) by {
            if q < i {
                assert(ps[q].range.end <= a);
            }
        }
        if i < q {
            assert(ps[i].call.end <= ps[q].call.start);
        }
    }
    assert forall|p: int, q: int|
        0 <= p < ps.len() && 0 <= q < ps.len() && is_outer(#[trigger] ps[p]) && is_outer(
            #[trigger] ps[q],
        ) && held(ps[p], a) && held(ps[q], b) implies ps[p].call.start <= ps[q].call.end by {
        if p < q {
            assert(ps[p].call.end <= ps[q].call.start);
        } else if q < p {
            assert(ps[q].range.end <= ps[p].range.start);
        }
    }
}

/// A range that touches no piece moved as one.
proof fn lemma_apart(ps: Seq<Piece>, len: int, n: int, a: int, b: int, end: int)
    requires
        n <= usize::MAX && map_wf(ps, len, n),
        0 <= a <= b <= len,
        b == a || b < end,
        apart(ps, a, end),
    ensures
        outside(ps, a),
        outside(ps, b),
        shift_upto(ps, a) == shift_upto(ps, b),
{
    let i = lemma_first_after(ps, 0, a);
    assert forall|k: int| 0 <= k < ps.len() && is_outer(#[trigger] ps[k]) implies !held(
        ps[k],
        b,
    ) by {
        assert(!held(ps[k], a));
    }
    if i < ps.len() {
        assert(!held(ps[i], a));
        assert(ps[i].range.end > a);
    }
    lemma_moved(ps, len, n, i, a);
    lemma_moved(ps, len, n, i, b);
}

/// `from..to` is where a search of `n` bytes writes the bytes `start..end` of
/// its expanded text.
pub open spec fn placed(ps: Seq<Piece>, n: int, start: int, end: int, from: int, to: int) -> bool {
    &&& from <= to <= n
    &&& forall|k: int|
        0 <= k < ps.len() && is_outer(#[trigger] ps[k]) ==> {
            &&& covers(ps[k], start, end) ==> from == ps[k].call.start && to == ps[k].call.end
            &&& held(ps[k], start) ==> from == ps[k].call.start
            &&& start < end && held(ps[k], end - 1) ==> to == ps[k].call.end
        }
    &&& apart(ps, start, end) ==> from == start - shift_upto(ps, start) && to - from == end - start
}

/// Where the first byte and the last are makes where the range is.
proof fn lemma_placed(ps: Seq<Piece>, len: int, n: int, start: int, end: int, from: int, to: int)
    requires
        n <= usize::MAX && map_wf(ps, len, n),
        0 <= start <= end <= len,
        outside(ps, start) ==> from == start - shift_upto(ps, start),
        forall|k: int|
            0 <= k < ps.len() && is_outer(#[trigger] ps[k]) && held(ps[k], start) ==> from
                == ps[k].call.start,
        ({
            let last = if start < end {
                end - 1
            } else {
                start
            };
            &&& outside(ps, last) ==> to == last - shift_upto(ps, last) + if start < end {
                1int
            } else {
                0
            }
            &&& forall|k: int|
                0 <= k < ps.len() && is_outer(#[trigger] ps[k]) && held(ps[k], last) ==> to
                    == ps[k].call.end
        }),
    ensures
        placed(ps, n, start, end, from, to),
        from <= to,
{
    let last = if start < end {
        end - 1
    } else {
        start
    };
    lemma_range(ps, len, n, start, last);
    if apart(ps, start, end) {
        lemma_apart(ps, len, n, start, last, end);
    }
}

/// The piece `j` was written inside the piece `i`, by a macro that the macros
/// of `i` lead to.
pub open spec fn inside(ps: Seq<Piece>, i: int, j: int) -> bool {
    &&& ps[i].range.start <= ps[j].range.start
    &&& ps[j].range.end <= ps[i].range.end
    &&& ps[i].chain@.len() < ps[j].chain@.len()
    &&& texts(ps[j].chain@).take(ps[i].chain@.len() as int) == texts(ps[i].chain@)
}

/// The pieces of the calls written so far under the macros `over`, in a text
/// that ends at `hi`: a tree, each piece before those inside it. Two pieces
/// are one inside the other or one after the other, and the macro that calls
/// a piece's macro has the piece around it.
#[verifier::opaque]
pub open spec fn tree(ps: Seq<Piece>, over: Seq<Seq<char>>, hi: int) -> bool {
    &&& tree_under(ps, over, hi)
    &&& tree_laid(ps)
    &&& tree_parents(ps, over.len())
}

/// Each piece ends by `hi`, and its chain goes on from the macros `over`.
pub open spec fn tree_under(ps: Seq<Piece>, over: Seq<Seq<char>>, hi: int) -> bool {
    forall|j: int|
        0 <= j < ps.len() ==> {
            &&& (#[trigger] ps[j]).range.start <= ps[j].range.end <= hi
            &&& over.len() < ps[j].chain@.len()
            &&& texts(ps[j].chain@).take(over.len() as int) == over
        }
}

/// Of two pieces, the later is after the other or inside it.
pub open spec fn tree_laid(ps: Seq<Piece>) -> bool {
    forall|i: int, j: int|
        0 <= i < j < ps.len() ==> (#[trigger] ps[i]).range.end <= (#[trigger] ps[j]).range.start
            || inside(ps, i, j)
}

/// Each piece more than one macro below the first `depth` has its parent.
pub open spec fn tree_parents(ps: Seq<Piece>, depth: nat) -> bool {
    forall|j: int|
        0 <= j < ps.len() && (#[trigger] ps[j]).chain@.len() > depth + 1 ==> has_parent(ps, j)
}

/// No pieces are a tree.
proof fn lemma_tree_none(over: Seq<Seq<char>>, hi: int)
    ensures
        tree(Seq::empty(), over, hi),
{
    reveal(tree);
}

/// A tree stays one when text comes after it.
proof fn lemma_tree_grow(ps: Seq<Piece>, over: Seq<Seq<char>>, lo: int, hi: int)
    requires
        tree(ps, over, lo),
        lo <= hi,
    ensures
        tree(ps, over, hi),
{
    reveal(tree);
}

/// A piece before `j` holds it, and is one macro less deep.
pub open spec fn has_parent(ps: Seq<Piece>, j: int) -> bool {
    exists|i: int| 0 <= i < j && parent(ps, i, j)
}

/// The piece `j` was written by a call in the definition the piece `i` is.
pub open spec fn parent(ps: Seq<Piece>, i: int, j: int) -> bool {
    inside(ps, i, j) && ps[i].chain@.len() + 1 == ps[j].chain@.len()
}

/// One more call after the tree `ps`: its own piece `p`, of the macro `name`,
/// and `inner`, the tree of those inside it.
spec fn a_call(
    ps: Seq<Piece>,
    over: Seq<Seq<char>>,
    lo: int,
    p: Piece,
    name: Seq<char>,
    inner: Seq<Piece>,
    hi: int,
) -> bool {
    &&& tree_under(ps, over, lo) && tree_laid(ps) && tree_parents(ps, over.len())
    &&& tree_under(inner, over.push(name), hi) && tree_laid(inner) && tree_parents(
        inner,
        over.len() + 1,
    )
    &&& p.range.start == lo && p.range.end == hi && lo <= hi
    &&& texts(p.chain@) == over.push(name)
    &&& forall|i: int| 0 <= i < inner.len() ==> lo <= (#[trigger] inner[i]).range.start
}

/// The bounds and chains of the pieces with one more call.
proof fn lemma_call_under(
    ps: Seq<Piece>,
    over: Seq<Seq<char>>,
    lo: int,
    p: Piece,
    name: Seq<char>,
    inner: Seq<Piece>,
    hi: int,
)
    requires
        a_call(ps, over, lo, p, name, inner, hi),
    ensures
        tree_under(ps.push(p) + inner, over, hi),
{
    let all = ps.push(p) + inner;
    let l = ps.len() as int;
    assert(p.chain@.len() == over.len() + 1) by {
        assert(texts(p.chain@).len() == p.chain@.len());
    }
    assert forall|j: int| 0 <= j < all.len() implies {
        &&& (#[trigger] all[j]).range.start <= all[j].range.end <= hi
        &&& over.len() < all[j].chain@.len()
        &&& texts(all[j].chain@).take(over.len() as int) == over
    } by {
        if j < l {
            assert(all[j] == ps[j]);
        } else if j == l {
            assert(over.push(name).take(over.len() as int) =~= over);
        } else {
            let q = inner[j - l - 1];
            assert(all[j] == q);
            let named = texts(q.chain@);
            assert(named.take(over.len() as int) =~= named.take(over.push(name).len() as int).take(
                over.len() as int,
            ));
            assert(over.push(name).take(over.len() as int) =~= over);
        }
    }
}

/// The order of the pieces with one more call.
proof fn lemma_call_laid(
    ps: Seq<Piece>,
    over: Seq<Seq<char>>,
    lo: int,
    p: Piece,
    name: Seq<char>,
    inner: Seq<Piece>,
    hi: int,
)
    requires
        a_call(ps, over, lo, p, name, inner, hi),
    ensures
        tree_laid(ps.push(p) + inner),
{
    let all = ps.push(p) + inner;
    let l = ps.len() as int;
    assert(p.chain@.len() == over.len() + 1) by {
        assert(texts(p.chain@).len() == p.chain@.len());
    }
    assert forall|i: int, j: int| 0 <= i < j < all.len() implies (#[trigger] all[i]).range.end <= (
    #[trigger] all[j]).range.start || inside(all, i, j) by {
        if j < l {
            assert(all[i] == ps[i] && all[j] == ps[j]);
            assert(ps[i].range.end <= ps[j].range.start || inside(ps, i, j));
        } else if i < l {
            assert(all[i] == ps[i]);
            if j > l {
                assert(all[j] == inner[j - l - 1]);
            }
        } else if i == l {
            assert(all[j] == inner[j - l - 1]);
        } else {
            let (x, y) = (i - l - 1, j - l - 1);
            assert(all[i] == inner[x] && all[j] == inner[y]);
            assert(inner[x].range.end <= inner[y].range.start || inside(inner, x, y));
        }
    }
}

/// The parents of the pieces with one more call.
proof fn lemma_call_parents(
    ps: Seq<Piece>,
    over: Seq<Seq<char>>,
    lo: int,
    p: Piece,
    name: Seq<char>,
    inner: Seq<Piece>,
    hi: int,
)
    requires
        a_call(ps, over, lo, p, name, inner, hi),
    ensures
        tree_parents(ps.push(p) + inner, over.len()),
{
    let all = ps.push(p) + inner;
    let l = ps.len() as int;
    assert(p.chain@.len() == over.len() + 1) by {
        assert(texts(p.chain@).len() == p.chain@.len());
    }
    assert forall|j: int|
        0 <= j < all.len() && (#[trigger] all[j]).chain@.len() > over.len() + 1 implies has_parent(
        all,
        j,
    ) by {
        if j < l {
            assert(all[j] == ps[j]);
            assert(has_parent(ps, j));
            let i = choose|i: int| 0 <= i < j && parent(ps, i, j);
            assert(all[i] == ps[i]);
            assert(parent(all, i, j));
        } else if j > l {
            let y = j - l - 1;
            assert(all[j] == inner[y]);
            if inner[y].chain@.len() > over.len() + 2 {
                assert(has_parent(inner, y));
                let x = choose|x: int| 0 <= x < y && parent(inner, x, y);
                assert(all[x + l + 1] == inner[x]);
                assert(parent(all, x + l + 1, j));
            } else {
                assert(all[l] == p);
                assert(parent(all, l, j));
            }
        }
    }
}

/// The pieces with those of one more call are a tree.
proof fn lemma_tree_call(
    ps: Seq<Piece>,
    over: Seq<Seq<char>>,
    lo: int,
    p: Piece,
    name: Seq<char>,
    inner: Seq<Piece>,
    hi: int,
)
    requires
        tree(ps, over, lo),
        tree(inner, over.push(name), hi),
        p.range.start == lo,
        p.range.end == hi,
        lo <= hi,
        texts(p.chain@) == over.push(name),
        forall|i: int| 0 <= i < inner.len() ==> lo <= (#[trigger] inner[i]).range.start,
    ensures
        tree(ps.push(p) + inner, over, hi),
{
    reveal(tree);
    lemma_call_under(ps, over, lo, p, name, inner, hi);
    lemma_call_laid(ps, over, lo, p, name, inner, hi);
    lemma_call_parents(ps, over, lo, p, name, inner, hi);
}

/// The macros whose expansion the bytes `start..end` are in: the name of each
/// piece that covers them, in the order of the pieces, the outermost first.
pub open spec fn macros_over(ps: Seq<Piece>, start: int, end: int) -> Seq<Seq<char>>
    decreases ps.len(),
{
    if ps.len() == 0 {
        Seq::empty()
    } else {
        let before = macros_over(ps.drop_last(), start, end);
        if covers(ps.last(), start, end) {
            before.push(ps.last().chain@.last()@)
        } else {
            before
        }
    }
}

/// The names of the chain of a piece, none without one.
pub open spec fn chain_of(p: Option<&Piece>) -> Seq<Seq<char>> {
    match p {
        Some(p) => texts(p.chain@),
        None => Seq::empty(),
    }
}

/// The names of the chain of the piece at `at`, none without one.
spec fn names_at(ps: Seq<Piece>, at: Option<usize>) -> Seq<Seq<char>> {
    match at {
        Some(i) => texts(ps[i as int].chain@),
        None => Seq::empty(),
    }
}

/// `best` is the last of the first `n` pieces that covers `start..end`.
spec fn last_over(ps: Seq<Piece>, n: int, start: int, end: int, best: Option<usize>) -> bool {
    match best {
        Some(b) => b < n && covers(ps[b as int], start, end) && forall|j: int|
            b < j < n ==> !covers(#[trigger] ps[j], start, end),
        None => forall|j: int| 0 <= j < n ==> !covers(#[trigger] ps[j], start, end),
    }
}

/// The next piece `k` that covers a range is one macro deeper than the last
/// one that did: the macro that calls its own is that one.
proof fn lemma_next_over(ps: Seq<Piece>, hi: int, k: int, start: int, end: int, best: Option<usize>)
    requires
        tree(ps, Seq::empty(), hi),
        0 <= k < ps.len(),
        start <= end,
        covers(ps[k], start, end),
        last_over(ps, k, start, end, best),
    ensures
        names_at(ps, best).push(ps[k].chain@.last()@) == texts(ps[k].chain@),
{
    reveal(tree);
    let names = texts(ps[k].chain@);
    if ps[k].chain@.len() > 1 {
        assert(has_parent(ps, k));
        let i = choose|i: int| 0 <= i < k && parent(ps, i, k);
        assert(covers(ps[i], start, end));
        assert(best is Some);
        let b = best.unwrap() as int;
        assert(i <= b);
        assert(ps[b].range.end <= ps[k].range.start || inside(ps, b, k));
        assert(inside(ps, b, k));
        if i < b {
            assert(ps[i].range.end <= ps[b].range.start || inside(ps, i, b));
            assert(inside(ps, i, b));
            assert(false);
        }
        assert(names_at(ps, best) =~= names.take(names.len() - 1));
    } else {
        if best is Some {
            let b = best.unwrap() as int;
            assert(ps[b].range.end <= ps[k].range.start || inside(ps, b, k));
            assert(0 < ps[b].chain@.len());
            assert(false);
        }
    }
    assert(names_at(ps, best).push(ps[k].chain@.last()@) =~= names);
}

/// Whether the edges of `at` lead to `to`.
pub open spec fn has_edge(edges: Seq<Vec<usize>>, at: int, to: usize) -> bool {
    0 <= at < edges.len() && edges[at]@.contains(to)
}

/// `c` is a cycle: its nodes are linked, and the last to the first.
pub open spec fn is_cycle(edges: Seq<Vec<usize>>, c: Seq<usize>) -> bool {
    &&& c.len() >= 1
    &&& forall|k: int| 0 <= k < c.len() - 1 ==> has_edge(edges, c[k] as int, #[trigger] c[k + 1])
    &&& has_edge(edges, c.last() as int, c[0])
}

/// The nodes `path` visits one after the other, each linked to the next.
pub open spec fn path_linked(edges: Seq<Vec<usize>>, path: Seq<usize>) -> bool {
    forall|k: int|
        0 <= k < path.len() - 1 ==> has_edge(edges, path[k] as int, #[trigger] path[k + 1])
}

/// A node is grey (`1`) when the path is on it.
pub open spec fn grey_is_path(state: Seq<u8>, path: Seq<usize>) -> bool {
    forall|k: int| 0 <= k < state.len() ==> (state[k] == 1) == path.contains(k as usize)
}

/// How many nodes the search has not reached.
pub open spec fn whites(state: Seq<u8>) -> nat
    decreases state.len(),
{
    if state.len() == 0 {
        0
    } else {
        whites(state.drop_last()) + if state.last() == 0 {
            1nat
        } else {
            0nat
        }
    }
}

/// A node that was reached stays reached.
pub open spec fn reached_stays(before: Seq<u8>, after: Seq<u8>) -> bool {
    &&& before.len() == after.len()
    &&& forall|k: int| 0 <= k < before.len() && before[k] != 0 ==> after[k] != 0
}

proof fn lemma_whites(before: Seq<u8>, after: Seq<u8>)
    requires
        reached_stays(before, after),
    ensures
        whites(after) <= whites(before),
        (exists|k: int| 0 <= k < before.len() && before[k] == 0 && after[k] != 0) ==> whites(after)
            < whites(before),
    decreases before.len(),
{
    if before.len() > 0 {
        let b = before.drop_last();
        let a = after.drop_last();
        assert(reached_stays(b, a));
        lemma_whites(b, a);
        let l = before.len() - 1;
        if exists|k: int| 0 <= k < before.len() && before[k] == 0 && after[k] != 0 {
            let k = choose|k: int| 0 <= k < before.len() && before[k] == 0 && after[k] != 0;
            if k < l {
                assert(b[k] == before[k] && a[k] == after[k]);
            }
        }
    }
}

proof fn lemma_reached_trans(s1: Seq<u8>, s2: Seq<u8>, s3: Seq<u8>)
    requires
        reached_stays(s1, s2),
        reached_stays(s2, s3),
    ensures
        reached_stays(s1, s3),
{
}

} // verus!
