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
//!
//! Verus: pending #4119

use std::collections::BTreeMap;
use std::ops::Range;
use std::sync::Arc;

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

impl Call {
    /// The number of arguments.
    #[must_use]
    pub fn arity(&self) -> usize {
        self.args.len()
    }
}

/// What a backtick of a search starts.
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

impl Scanned {
    /// Its bytes.
    #[must_use]
    pub fn span(&self) -> Range<usize> {
        match self {
            Self::Call(call) => call.span.clone(),
            Self::Malformed { span, .. } => span.clone(),
        }
    }
}

/// The calls of `text`, in order: text between two backticks, outside a
/// double-quoted value and a comment (three backticks), where a backslash
/// escapes the next character.
#[must_use]
pub fn calls(text: &str) -> Vec<Scanned> {
    let bytes = text.as_bytes();
    let mut out = Vec::new();
    let mut quoted = false;
    let mut at = 0;
    while at < bytes.len() {
        match bytes[at] {
            b'\\' => at += 2,
            b'"' => {
                quoted = !quoted;
                at += 1;
            }
            b'`' if !quoted && bytes[at..].starts_with(b"```") => {
                // A comment, to the next three backticks (or the end).
                at = find(bytes, at + 3, b"```").map_or(bytes.len(), |end| end + 3);
            }
            b'`' if !quoted => {
                let Some(close) = closing_backtick(bytes, at + 1) else {
                    // A quote in the call that is never closed hides its
                    // closing backtick.
                    if let Some(close) = find(bytes, at + 1, b"`") {
                        out.push(Scanned::Malformed {
                            span: at..close + 1,
                            message: "the call's quotes are not balanced".to_owned(),
                        });
                        at = close + 1;
                        continue;
                    }
                    out.push(Scanned::Malformed {
                        span: at..bytes.len(),
                        message: "this backtick is never closed".to_owned(),
                    });
                    break;
                };
                out.push(call_at(text, at, close));
                at = close + 1;
            }
            _ => at += 1,
        }
    }
    out
}

fn find(bytes: &[u8], from: usize, needle: &[u8]) -> Option<usize> {
    bytes
        .get(from..)?
        .windows(needle.len())
        .position(|window| window == needle)
        .map(|at| at + from)
}

/// The backtick that closes a call whose content starts at `from`: the next
/// one outside a double-quoted argument, a backslash escaping the next byte.
fn closing_backtick(bytes: &[u8], from: usize) -> Option<usize> {
    let mut quoted = false;
    let mut at = from;
    while at < bytes.len() {
        match bytes[at] {
            b'\\' => at += 1,
            b'"' => quoted = !quoted,
            b'`' if !quoted => return Some(at),
            _ => {}
        }
        at += 1;
    }
    None
}

/// The call between the backticks at `open` and `close`.
fn call_at(text: &str, open: usize, close: usize) -> Scanned {
    let span = open..close + 1;
    let malformed = |message: &str| Scanned::Malformed {
        span: span.clone(),
        message: message.to_owned(),
    };
    let inner = text.get(open + 1..close).unwrap_or_default();
    let lead = inner.len() - inner.trim_start().len();
    let content = inner.trim();
    if content.is_empty() {
        return malformed("an empty call names no macro");
    }
    let name_end = content
        .find(|c: char| c == '(' || c.is_whitespace() || c == '"')
        .unwrap_or(content.len());
    let name = content.get(..name_end).unwrap_or_default();
    if name.is_empty() {
        return malformed("a call starts with the macro's name");
    }
    let name_start = open + 1 + lead;
    let rest = content.get(name_end..).unwrap_or_default();
    let args = if rest.is_empty() {
        Vec::new()
    } else {
        let Some(list) = rest.strip_prefix('(').and_then(|r| r.strip_suffix(')')) else {
            if rest.starts_with('(') && !rest.ends_with(')') {
                return malformed("the call's parentheses are not balanced");
            }
            return malformed("a call is `name` or `name(arguments)`");
        };
        match split_arguments(list) {
            Ok(args) => args,
            Err(message) => return malformed(message),
        }
    };
    Scanned::Call(Call {
        span,
        name: name.to_owned(),
        name_span: name_start..name_start + name.len(),
        args,
    })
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
#[must_use]
pub fn substitute(definition: &str, names: &[String], values: &[String]) -> String {
    let mut out = String::with_capacity(definition.len());
    let mut rest = definition;
    while let Some(open) = rest.find('$') {
        out.push_str(rest.get(..open).unwrap_or_default());
        let after = rest.get(open + 1..).unwrap_or_default();
        let replaced = after.find('$').and_then(|close| {
            let word = after.get(..close)?;
            let at = names.iter().position(|name| name == word)?;
            Some((values.get(at)?, close))
        });
        if let Some((value, close)) = replaced {
            out.push_str(value);
            rest = after.get(close + 1..).unwrap_or_default();
        } else {
            out.push('$');
            rest = after;
        }
    }
    out.push_str(rest);
    out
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
