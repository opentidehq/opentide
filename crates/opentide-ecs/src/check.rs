//! What the Elastic query engines need to check a query against ECS, once the
//! caller knows the query reads ECS indices ([`indices_are_ecs`]): a field's
//! type ([`field_type`]), whether a literal can be a term of that type
//! ([`value_problem`]), and whether an unknown name is a near miss of an ECS
//! field ([`unknown_field`]).
//!
//! ECS stays an open list: a field outside it is a warning only when it sits
//! under an ECS field set and is a near miss of an ECS field, so the check
//! reads as a typo detector. Custom fields (`labels.*`, objects, flattened
//! fields, Elastic Defend's `*.Ext.*`) and integration namespaces
//! (`azure.*`, `okta.*`, `winlog.*`) are never checked.

use crate::{field, fields, version, with_prefix};
use opentide_core::datasets::{self, DatasetKind};
use opentide_core::platform::PlatformId;
use opentide_core::{Diagnostic, Range, Severity, codes};
use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::rc::Rc;
use std::sync::OnceLock;
use vstd::prelude::*;

/// What Elasticsearch can do with a field of a type, in a query.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ValueType {
    /// `keyword`, `constant_keyword`, `wildcard`, `text`, `match_only_text`.
    String,
    /// `long`, `integer`, `float`, `scaled_float`, and the other numbers.
    Numeric,
    Ip,
    /// `date`, `date_nanos`.
    Date,
    Boolean,
}

impl ValueType {
    /// The ECS (or Elasticsearch mapping) type name's class; `None` for
    /// types whose query behaviour is not checked (`object`, `nested`,
    /// `flattened`, `geo_point`, ...).
    pub fn of(type_name: &str) -> Option<Self> {
        Some(match type_name {
            "keyword" | "constant_keyword" | "wildcard" | "text" | "match_only_text" => {
                Self::String
            }
            "long" | "integer" | "short" | "byte" | "unsigned_long" | "double" | "float"
            | "half_float" | "scaled_float" => Self::Numeric,
            "ip" => Self::Ip,
            "date" | "date_nanos" => Self::Date,
            "boolean" => Self::Boolean,
            _ => return None,
        })
    }

    /// An ES|QL parameter type's class (`keyword`, `long`, `ip`, ...).
    pub fn of_esql(type_name: &str) -> Option<Self> {
        Some(match type_name {
            "keyword" | "text" => Self::String,
            "integer" | "long" | "double" | "unsigned_long" | "float" | "counter_integer"
            | "counter_long" | "counter_double" => Self::Numeric,
            "ip" => Self::Ip,
            "date" | "date_nanos" => Self::Date,
            "boolean" => Self::Boolean,
            _ => return None,
        })
    }
}

/// The Elasticsearch field types `visibility.toml` columns may have, so a
/// declared type can be named with the catalog's `'static` strings.
const ELASTIC_TYPES: &[&str] = &[
    "binary",
    "boolean",
    "byte",
    "constant_keyword",
    "date",
    "date_nanos",
    "double",
    "flattened",
    "float",
    "geo_point",
    "half_float",
    "integer",
    "ip",
    "keyword",
    "long",
    "match_only_text",
    "nested",
    "object",
    "scaled_float",
    "short",
    "text",
    "unsigned_long",
    "version",
    "wildcard",
];

/// Declared field name to declared type.
type Fields = Rc<BTreeMap<String, Option<String>>>;

/// `merge` as it was: each ECS diagnostic compared with every finding. [`merge`] gives the
/// same result faster (proved, `merge_entries`); the tests compare the two.
#[cfg(test)]
fn merge_pairwise(found: &mut Vec<Diagnostic>, ecs: Vec<Diagnostic>) {
    for d in ecs {
        if d.severity == Severity::Error {
            if found
                .iter()
                .any(|f| f.severity == Severity::Error && overlaps(f.range, d.range))
            {
                continue;
            }
            found.retain(|f| !(f.severity == Severity::Hint && overlaps(f.range, d.range)));
        }
        if !found
            .iter()
            .any(|f| f.code == d.code && f.range == d.range && f.message == d.message)
        {
            found.push(d);
        }
    }
}

thread_local! {
    /// The fields the workspace declares for the indices of the query being
    /// checked ([`with_declared_fields`]): name to declared type.
    static DECLARED: RefCell<Option<Fields>> =
        const { RefCell::new(None) };
}

/// The columns elastic log sources in `visibility.toml` list for the indices
/// a query reads (`index` names, `FROM` patterns): those of every declared
/// index a read name or pattern covers, or that covers it. A comma-separated
/// entry is split; exclusions (`-x*`), a `::` selector and a cross-cluster
/// prefix are dropped. Columns on a pattern (`logs-custom.*`) apply to every
/// index it matches. Where several log sources declare a field, an exact
/// name's declaration wins over a pattern's, and an earlier one over a
/// later one.
pub fn declared_fields<S: AsRef<str>>(indices: &[S]) -> BTreeMap<String, Option<String>> {
    let datasets = datasets::current();
    let read: Vec<&str> = indices
        .iter()
        .flat_map(|i| i.as_ref().split(','))
        .map(str::trim)
        .filter(|n| !n.is_empty() && !n.starts_with('-'))
        .map(|n| n.split_once("::").map_or(n, |(n, _)| n))
        .map(|n| n.rsplit_once(':').map_or(n, |(_, n)| n))
        .collect();
    let mut out = BTreeMap::new();
    let mut sources: Vec<_> = datasets
        .sources_with_columns(PlatformId::Elastic.as_str())
        .collect();
    sources.sort_by_key(|s| s.name.contains('*'));
    for source in sources {
        if !read
            .iter()
            .any(|r| DatasetKind::Indices.covers(&source.name, r))
        {
            continue;
        }
        for column in &source.columns {
            out.entry(column.name.clone())
                .or_insert_with(|| column.type_name.clone());
        }
    }
    out
}

/// Run `f`, the ECS checks of a query that reads `indices`, with the fields
/// the workspace declares for them ([`declared_fields`]) counted as mapped:
/// [`unknown_field`] never reports one, and [`field_type`] gives its declared
/// type (#146).
pub fn with_declared_fields<S: AsRef<str>, R>(indices: &[S], f: impl FnOnce() -> R) -> R {
    struct Restore(Option<Fields>);
    impl Drop for Restore {
        fn drop(&mut self) {
            let previous = self.0.take();
            DECLARED.with(|d| *d.borrow_mut() = previous);
        }
    }
    let fields = declared_fields(indices);
    let previous = DECLARED.with(|d| d.borrow_mut().replace(Rc::new(fields)));
    let _restore = Restore(previous);
    f()
}

/// The declared type of `name` in the current scope: `None` when the field
/// is not declared, `Some(None)` when it is, with a type the checks do not
/// know.
#[expect(
    clippy::option_option,
    reason = "three answers, as documented above: not declared, declared with an unknown type, declared with a known one"
)]
pub(crate) fn declared_type(name: &str) -> Option<Option<&'static str>> {
    DECLARED.with(|d| {
        let fields = d.borrow();
        let type_name = fields.as_ref()?.get(name)?;
        Some(
            type_name
                .as_deref()
                .and_then(|t| ELASTIC_TYPES.iter().find(|k| **k == t).copied()),
        )
    })
}

/// Multi-field suffixes ECS and Elastic integrations add under a field:
/// `.text` (ECS), `.keyword`, and Elastic Defend's `.caseless`.
const MULTI_FIELDS: &[&str] = &["text", "keyword", "caseless"];

/// The ECS type a query's field name reads: the field's own, or for a
/// multi-field of a string field (`process.name.caseless`) a string. `None`
/// for a field outside ECS, a multi-field of a non-string field, or a type
/// that is not checked.
pub fn field_type(name: &str) -> Option<(ValueType, &'static str)> {
    if let Some(declared) = declared_type(name) {
        let type_name = declared?;
        return ValueType::of(type_name).map(|t| (t, type_name));
    }
    if let Some((parent, suffix)) = name.rsplit_once('.')
        && MULTI_FIELDS.contains(&suffix)
        && let Some(declared) = declared_type(parent)
    {
        return declared
            .filter(|t| ValueType::of(t) == Some(ValueType::String))
            .map(|t| (ValueType::String, t));
    }
    if let Some(f) = field(name) {
        return ValueType::of(&f.type_name).map(|t| (t, f.type_name.as_str()));
    }
    let (parent, suffix) = name.rsplit_once('.')?;
    if !MULTI_FIELDS.contains(&suffix) {
        return None;
    }
    let parent = field(parent)?;
    (ValueType::of(&parent.type_name) == Some(ValueType::String))
        .then_some((ValueType::String, parent.type_name.as_str()))
}

/// Whether `name` is an object in ECS (a field set such as `host`, or an
/// `object` field such as `labels`) rather than a field that holds a value.
pub fn is_object(name: &str) -> bool {
    if let Some(declared) = declared_type(name) {
        return matches!(declared, Some("object" | "nested" | "flattened"));
    }
    match field(name) {
        Some(f) => f.type_name == "object",
        None => !with_prefix(&format!("{name}.")).is_empty(),
    }
}

/// Top-level ECS field sets (`process`, `source`, `host`, ...): names with
/// fields under them. Top-level fields (`message`, `tags`, `@timestamp`) and
/// `labels` (custom by design) are not field sets.
fn field_sets() -> &'static BTreeSet<&'static str> {
    static SETS: OnceLock<BTreeSet<&'static str>> = OnceLock::new();
    SETS.get_or_init(|| {
        fields()
            .iter()
            .filter_map(|f| f.name.split_once('.').map(|(root, _)| root))
            .filter(|root| *root != "labels")
            .collect()
    })
}

/// The ECS field `name` most likely meant, when `name` is not in ECS, sits
/// under an ECS field set, is not under a custom-allowed object, and is a
/// near miss of an ECS field (`process.nmae` → `process.name`). `None`
/// otherwise: ECS allows custom fields, so only a near miss is reported.
pub fn unknown_field(name: &str) -> Option<String> {
    // A field the workspace declares is mapped, and so are its multi-fields.
    if declared_type(name).is_some()
        || name
            .rsplit_once('.')
            .is_some_and(|(parent, s)| MULTI_FIELDS.contains(&s) && declared_type(parent).is_some())
    {
        return None;
    }
    // `process.nmae.caseless`: the near miss is in the parent.
    if let Some((parent, suffix)) = name.rsplit_once('.')
        && MULTI_FIELDS.contains(&suffix)
        && field(name).is_none()
        && field(parent).is_none()
    {
        return near_miss(parent).map(|p| format!("{p}.{suffix}"));
    }
    near_miss(name).map(str::to_string)
}

fn near_miss(name: &str) -> Option<&'static str> {
    if name.is_empty()
        || name.contains(['*', '?', '[', ' '])
        || name.starts_with('.')
        || name.ends_with('.')
        || field(name).is_some()
        || field_type(name).is_some()
    {
        return None;
    }
    let (root, _) = name.split_once('.')?;
    if !field_sets().contains(root) {
        return None;
    }
    let segments: Vec<&str> = name.split('.').collect();
    // Elastic Defend's extension namespace (`process.Ext.*`, `file.Ext.*`).
    if segments.contains(&"Ext") {
        return None;
    }
    // Under an object, flattened, or nested field, any child is custom. Under
    // a leaf, the name is a multi-field ECS does not list.
    if (1..segments.len()).any(|end| field(&segments[..end].join(".")).is_some()) {
        return None;
    }
    // Whether a near miss is reported at all is this check's threshold
    // (strsim's optimal string alignment distance, a swapped pair one edit);
    // among the fields within it, the shared rule chooses
    // ([`opentide_core::suggest::best`]).
    let limit = if name.len() >= 16 { 2 } else { 1 };
    let near = with_prefix(&format!("{root}."))
        .iter()
        .filter(|candidate| candidate.name.len().abs_diff(name.len()) <= limit)
        .map(|candidate| candidate.name.as_str())
        .filter(|candidate| strsim::osa_distance(candidate, name) <= limit);
    opentide_core::suggest::best(name, near)
}

/// `ecs_unknown_field` (warning) for `name` at `range`, when
/// [`unknown_field`] finds the ECS field it most likely meant. `range` is
/// computed only then: a range costs a scan of the source, and a query can
/// name thousands of fields.
pub fn unknown_field_diagnostic(name: &str, range: impl FnOnce() -> Range) -> Option<Diagnostic> {
    let suggestion = unknown_field(name)?;
    let range = range();
    Some(
        Diagnostic::warning(
            codes::ECS_UNKNOWN_FIELD,
            format!(
                "`{name}` is not an ECS {} field; did you mean `{suggestion}`? (ECS allows custom fields, so this is a warning)",
                version()
            ),
            range,
        )
        .with_suggestion(suggestion),
    )
}

/// `ecs_type_mismatch` (error): `name`, an ECS field of `type_name`, cannot
/// take `what` (`a wildcard`, `LIKE`, ...).
pub fn type_mismatch(name: &str, type_name: &str, what: &str, range: Range) -> Diagnostic {
    let parent = name
        .rsplit_once('.')
        .filter(|(_, s)| MULTI_FIELDS.contains(s))
        .map(|(p, _)| p);
    let source =
        if declared_type(name).is_some() || parent.is_some_and(|p| declared_type(p).is_some()) {
            "visibility.toml".to_string()
        } else {
            format!("ECS {}", version())
        };
    Diagnostic::error(
        codes::ECS_TYPE_MISMATCH,
        format!(
            "`{name}` is a `{type_name}` field in {source}: Elasticsearch rejects {what} on it"
        ),
        range,
    )
}

/// Why `value`, a literal compared with a field of `value_type`, cannot be
/// one of its terms; `None` when it can, or when that is not certain.
/// Elasticsearch fails the query (`failed to create query`) for such a term.
pub fn value_problem(value_type: ValueType, value: &str) -> Option<&'static str> {
    let value = value.trim();
    if value.is_empty() {
        return None;
    }
    match value_type {
        ValueType::String => None,
        ValueType::Numeric => value.parse::<f64>().is_err().then_some("is not a number"),
        ValueType::Ip => {
            if is_ip_or_cidr(value) {
                return None;
            }
            let shaped = value
                .chars()
                .all(|c| c.is_ascii_hexdigit() || matches!(c, '.' | ':' | '/' | '%'));
            // An address with leading zeros or a zone id may be accepted by
            // Elasticsearch's parser and not by Rust's: only a value that
            // cannot be an address at all is reported.
            (!shaped || !value.contains(['.', ':'])).then_some("is not an IP address or CIDR block")
        }
        // Date formats and date math are many; only a value with no digit
        // that is not date math (`now`, `now/d`) is certainly not a date.
        ValueType::Date => (!value.bytes().any(|b| b.is_ascii_digit())
            && !value.to_ascii_lowercase().starts_with("now"))
        .then_some("is not a date"),
        ValueType::Boolean => (!value.eq_ignore_ascii_case("true")
            && !value.eq_ignore_ascii_case("false"))
        .then_some("is not true or false"),
    }
}

fn is_ip_or_cidr(value: &str) -> bool {
    let (address, prefix) = match value.split_once('/') {
        Some((a, p)) => (a, Some(p)),
        None => (value, None),
    };
    let Ok(ip) = address.parse::<std::net::IpAddr>() else {
        return false;
    };
    match prefix {
        None => true,
        Some(p) => p
            .parse::<u8>()
            .is_ok_and(|p| p <= if ip.is_ipv4() { 32 } else { 128 }),
    }
}

/// Whether one index name or pattern, as a rule or `FROM` names it, holds ECS
/// documents: an integration data stream (`logs-*`, `logs-endpoint.events.*`).
/// A cross-cluster prefix (`remote:`) is ignored; the failure store
/// (`::failures`) is not ECS.
pub fn is_ecs_index(name: &str) -> bool {
    let name = name.trim();
    let (name, selector) = match name.split_once("::") {
        Some((n, s)) => (n, Some(s)),
        None => (name, None),
    };
    if selector.is_some_and(|s| s != "data") {
        return false;
    }
    let name = name.rsplit_once(':').map_or(name, |(_, n)| n);
    name.starts_with("logs-")
}

/// Whether every index a query reads holds ECS documents: at least one name,
/// and each one ([`is_ecs_index`]) ECS. Exclusions (`-logs-test*`) only
/// narrow the set. A comma-separated entry is split.
pub fn indices_are_ecs<S: AsRef<str>>(indices: &[S]) -> bool {
    let names: Vec<&str> = indices
        .iter()
        .flat_map(|i| i.as_ref().split(','))
        .map(str::trim)
        .filter(|n| !n.is_empty() && !n.starts_with('-'))
        .collect();
    !names.is_empty() && names.iter().all(|n| is_ecs_index(n))
}

/// `elastic_dataset_not_declared` (warning) for an index name or pattern a
/// rule or `FROM` reads, when the workspace has elastic log sources and no
/// `name` of one covers or reaches it. Opt-in: a workspace with no elastic
/// log source gets nothing. An exclusion (`-logs-test*`) only narrows, and the `::data`
/// or `::failures` selector reads the same index.
pub fn index_not_declared(name: &str, range: Range) -> Option<Diagnostic> {
    let name = name.trim();
    if name.is_empty() || name.starts_with('-') {
        return None;
    }
    let bare = name.split_once("::").map_or(name, |(n, _)| n);
    let status = datasets::current().status(PlatformId::Elastic.as_str(), bare);
    (status == datasets::Declaration::Undeclared).then(|| {
        Diagnostic::warning(
            codes::ELASTIC_DATASET_NOT_DECLARED,
            format!(
                "index pattern `{bare}` is not declared: no elastic log source in visibility.toml names it or a pattern that covers it"
            ),
            range,
        )
        .with_undeclared(PlatformId::Elastic, bare)
    })
}

#[cfg(test)]
fn overlaps(a: Range, b: Range) -> bool {
    let key = |p: opentide_core::Position| (p.line, p.character);
    key(a.start) < key(b.end) && key(b.start) < key(a.end) || a == b
}

thread_local! {
    /// [`merge_steps`].
    static MERGE_STEPS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

/// How many diagnostics [`merge`] has looked at on this thread, each index lookup counting
/// one: for the test that holds it to linear (a work count, not a wall clock).
#[cfg(test)]
fn merge_steps() -> usize {
    MERGE_STEPS.get()
}

// The merge, proved (#2638): `merge_kept` gives the diagnostics `merge_pairwise` keeps, in its
// order, read over `Item`s, what the merge looks at of a diagnostic.

/// An error, in `Item::kind`.
#[verus_verify]
pub(crate) const ERROR: u8 = 0;

/// A hint, in `Item::kind`.
#[verus_verify]
pub(crate) const HINT: u8 = 1;

/// Any other severity, in `Item::kind`.
#[verus_verify]
pub(crate) const OTHER: u8 = 2;

/// What the merge reads of a diagnostic.
#[verus_verify]
pub(crate) struct Item {
    /// `ERROR`, `HINT` or `OTHER`.
    pub(crate) kind: u8,
    /// The same number for two diagnostics exactly when their code, range and message are equal.
    pub(crate) id: usize,
    /// Its range's start, by `key`.
    pub(crate) start: u64,
    /// Its range's end, by `key`.
    pub(crate) end: u64,
}

/// A position as one number: the line in the high 32 bits, the character in the low ones.
#[verus_spec(k => ensures k == line as int * 0x1_0000_0000 + character as int)]
fn key(line: u32, character: u32) -> u64 {
    proof! {
        assert(line as int * 0x1_0000_0000 <= 0xffff_ffff * 0x1_0000_0000) by (nonlinear_arith)
            requires
                line <= 0xffff_ffff,
        ;
    }
    u64::from(line) * 0x1_0000_0000 + u64::from(character)
}

/// How many of `spans`, ordered by start, start before `end`.
#[verus_spec(p =>
    requires
        ordered(spans@),
    ensures
        p <= spans.len(),
        forall|t: int| 0 <= t < p ==> (#[trigger] spans@[t]).0 < end,
        forall|t: int| p <= t < spans.len() ==> (#[trigger] spans@[t]).0 >= end,
)]
fn starting_before(spans: &[(u64, u64)], end: u64) -> usize {
    let mut lo = 0;
    let mut hi = spans.len();
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            lo <= hi <= spans.len(),
            ordered(spans@),
            forall|t: int| 0 <= t < lo ==> (#[trigger] spans@[t]).0 < end,
            forall|t: int| hi <= t < spans.len() ==> (#[trigger] spans@[t]).0 >= end,
        decreases hi - lo,
    ))]
    while lo < hi {
        let mid = lo + (hi - lo) / 2;
        if spans[mid].0 < end {
            proof! {
                assert forall|t: int| 0 <= t <= mid implies (#[trigger] spans@[t]).0 < end by {
                    if t < mid {
                        assert(!before(spans@[mid as int], spans@[t]));
                    }
                }
            }
            lo = mid + 1;
        } else {
            proof! {
                assert forall|t: int| mid <= t < spans.len() implies (#[trigger] spans@[t]).0
                    >= end by {
                    if t > mid {
                        assert(!before(spans@[t], spans@[mid as int]));
                    }
                }
            }
            hi = mid;
        }
    }
    lo
}

/// The first of `spans`, in order, that does not come before `(start, end)`.
#[verus_spec(q =>
    requires
        ordered(spans@),
    ensures
        q <= spans.len(),
        forall|t: int| 0 <= t < q ==> before(#[trigger] spans@[t], (start, end)),
        forall|t: int| q <= t < spans.len() ==> !before(#[trigger] spans@[t], (start, end)),
)]
fn lower(spans: &[(u64, u64)], start: u64, end: u64) -> usize {
    let mut lo = 0;
    let mut hi = spans.len();
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            lo <= hi <= spans.len(),
            ordered(spans@),
            forall|t: int| 0 <= t < lo ==> before(#[trigger] spans@[t], (start, end)),
            forall|t: int| hi <= t < spans.len() ==> !before(#[trigger] spans@[t], (start, end)),
        decreases hi - lo,
    ))]
    while lo < hi {
        let mid = lo + (hi - lo) / 2;
        let (s, e) = spans[mid];
        if s < start || s == start && e < end {
            proof! {
                assert forall|t: int| 0 <= t <= mid implies before(
                    #[trigger] spans@[t],
                    (start, end),
                ) by {
                    if t < mid {
                        assert(!before(spans@[mid as int], spans@[t]));
                    }
                }
            }
            lo = mid + 1;
        } else {
            proof! {
                assert forall|t: int| mid <= t < spans.len() implies !before(
                    #[trigger] spans@[t],
                    (start, end),
                ) by {
                    if t > mid {
                        assert(!before(spans@[t], spans@[mid as int]));
                    }
                }
            }
            hi = mid;
        }
    }
    lo
}

/// Whether `(start, end)` is one of `spans`.
#[verus_spec(r =>
    requires
        ordered(spans@),
    ensures
        r == exists|t: int| 0 <= t < spans.len() && #[trigger] spans@[t] == (start, end),
)]
fn holds(spans: &[(u64, u64)], start: u64, end: u64) -> bool {
    let q = lower(spans, start, end);
    if q < spans.len() && spans[q].0 == start && spans[q].1 == end {
        return true;
    }
    proof! {
        assert forall|t: int| 0 <= t < spans.len() implies #[trigger] spans@[t] != (start, end) by {
            if t >= q && t > q {
                assert(!before(spans@[t], spans@[q as int]));
            }
        }
    }
    false
}

/// Whether one of the engine's errors, ordered with `reach` the largest end up to each,
/// overlaps `(start, end)`.
#[verus_spec(r =>
    requires
        ordered(engine@),
        reaches(engine@, reach@),
    ensures
        r == exists|t: int| 0 <= t < engine.len() && crosses(#[trigger] engine@[t], (start, end)),
)]
fn crosses_engine(engine: &[(u64, u64)], reach: &[u64], start: u64, end: u64) -> bool {
    let p = starting_before(engine, end);
    if p > 0 {
        proof! {
            lemma_reach(engine@, reach@, p - 1);
        };
    }
    if p > 0 && reach[p - 1] > start {
        proof_decl! { let ghost u = choose|u: int| 0 <= u <= p - 1 && (#[trigger] engine@[u]).1 == reach@[p - 1]; }
        proof! { assert(crosses(engine@[u], (start, end))); }
        return true;
    }
    if holds(engine, start, end) {
        proof_decl! { let ghost u = choose|u: int| 0 <= u < engine.len() && #[trigger] engine@[u] == (start, end); }
        proof! { assert(crosses(engine@[u], (start, end))); }
        return true;
    }
    proof! {
        assert forall|t: int| 0 <= t < engine.len() implies !crosses(
            #[trigger] engine@[t],
            (start, end),
        ) by {
            if t < p {
                assert(engine@[t].1 <= reach@[p - 1]);
            }
        }
    }
    false
}

/// The ECS errors added, in order by start, then end: a `BTreeSet`, whose order on
/// `(u64, u64)` is `before`'s, so an error is added in O(log n), never by shifting the others.
/// Trusted (docs/internal/proofs.md): its view is what it holds, in its order.
#[verus_verify(external_body)]
pub(crate) struct Added {
    set: std::collections::BTreeSet<(u64, u64)>,
}

#[verus_verify]
impl Added {
    /// None added.
    #[verus_verify(external_body)]
    #[verus_spec(r => ensures r@ == Seq::<(u64, u64)>::empty())]
    fn new() -> Self {
        Added {
            set: std::collections::BTreeSet::new(),
        }
    }

    /// The last span, in order, to start before `end` (`split_before` at its position plus
    /// one), or `None` when none does.
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        requires
            ordered(self@),
        ensures
            r matches Some(x) ==> exists|p: int|
                #[trigger] split_before(self@, end, p) && 0 < p && self@[p - 1] == x,
            r is None ==> split_before(self@, end, 0),
    )]
    fn last_before(&self, end: u64) -> Option<(u64, u64)> {
        self.set.range(..(end, 0)).next_back().copied()
    }

    /// Whether `(start, end)` is one of the spans.
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        ensures
            r == exists|t: int| 0 <= t < self@.len() && #[trigger] self@[t] == (start, end),
    )]
    fn contains(&self, start: u64, end: u64) -> bool {
        self.set.contains(&(start, end))
    }

    /// Adds `x`, which it does not hold, in its place: after the spans before it.
    #[verus_verify(external_body)]
    #[verus_spec(
        requires
            ordered(old(self)@),
            forall|t: int| 0 <= t < old(self)@.len() ==> #[trigger] old(self)@[t] != x,
        ensures
            exists|q: int|
                0 <= q <= old(self)@.len() && (forall|t: int|
                    0 <= t < q ==> before(#[trigger] old(self)@[t], x)) && (forall|t: int|
                    q <= t < old(self)@.len() ==> !before(#[trigger] old(self)@[t], x))
                    && final(self)@ == old(self)@.insert(q, x),
    )]
    fn insert(&mut self, x: (u64, u64)) {
        self.set.insert(x);
    }
}

/// Whether one of the errors added overlaps `(start, end)`: the last to start before `end`
/// reaches furthest, as their ends rise.
#[verus_spec(r =>
    requires
        rising(added@),
    ensures
        r == exists|t: int| 0 <= t < added@.len() && crosses(#[trigger] added@[t], (start, end)),
)]
fn crosses_added(added: &Added, start: u64, end: u64) -> bool {
    proof! {
        assert forall|t: int, u: int| 0 <= t < u < added@.len() implies !before(
            #[trigger] added@[u],
            #[trigger] added@[t],
        ) by {
            assert(before(added@[t], added@[u]));
        }
    }
    let last = added.last_before(end);
    proof_decl! {
        let ghost p: int = match last {
            Some(x) => choose|p: int|
                #[trigger] split_before(added@, end, p) && 0 < p && added@[p - 1] == x,
            None => 0,
        };
    }
    proof! { assert(split_before(added@, end, p)); }
    let reach = match last {
        Some(x) => x.1 > start,
        None => false,
    };
    if reach {
        proof! { assert(crosses(added@[p - 1], (start, end))); }
        return true;
    }
    if added.contains(start, end) {
        proof_decl! { let ghost u = choose|u: int| 0 <= u < added@.len() && #[trigger] added@[u] == (start, end); }
        proof! { assert(crosses(added@[u], (start, end))); }
        return true;
    }
    proof! {
        assert forall|t: int| 0 <= t < added@.len() implies !crosses(
            #[trigger] added@[t],
            (start, end),
        ) by {
            if t < p - 1 {
                assert(added@[t].1 <= added@[p - 1].1);
            }
        }
    }
    false
}

/// The largest end of `spans` up to each.
#[verus_spec(reach => ensures reaches(spans@, reach@))]
fn reach_of(spans: &[(u64, u64)]) -> Vec<u64> {
    let mut reach: Vec<u64> = Vec::with_capacity(spans.len());
    let mut t = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            t <= spans.len(),
            reach.len() == t,
            forall|w: int|
                0 <= w < t ==> #[trigger] reach@[w] == if w > 0 && reach@[w - 1] > spans@[w].1 {
                    reach@[w - 1]
                } else {
                    spans@[w].1
                },
        decreases spans.len() - t,
    ))]
    while t < spans.len() {
        let e = spans[t].1;
        let max = if t > 0 && reach[t - 1] > e {
            reach[t - 1]
        } else {
            e
        };
        reach.push(max);
        t += 1;
    }
    reach
}

/// The ranges of the engine's errors (among the first `found` diagnostics), sorted by start,
/// then end: each an engine error's, every engine error's among them.
#[verus_spec(r =>
    requires
        found <= items.len(),
    ensures
        ordered(r@),
        forall|u: int| 0 <= u < r.len() ==> #[trigger] engine_error(r@, items@, found as int, u),
        forall|k: int|
            0 <= k < found && (#[trigger] items@[k]).kind == ERROR ==> exists|u: int|
                0 <= u < r.len() && #[trigger] r@[u] == span(items@[k]),
)]
fn engine_spans(items: &[Item], found: usize) -> Vec<(u64, u64)> {
    proof! { broadcast use vstd::laws_cmp::group_laws_cmp, vstd::seq_lib::group_to_multiset_ensures; }

    let mut spans: Vec<(u64, u64)> = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            found <= items.len(),
            i <= found,
            forall|u: int|
                0 <= u < spans.len() ==> #[trigger] engine_error(spans@, items@, found as int, u),
            forall|k: int|
                0 <= k < i && (#[trigger] items@[k]).kind == ERROR ==> exists|u: int|
                    0 <= u < spans.len() && #[trigger] spans@[u] == span(items@[k]),
        decreases found - i,
    ))]
    while i < found {
        if items[i].kind == ERROR {
            proof_decl! { let ghost spans0 = spans@; }
            spans.push((items[i].start, items[i].end));
            proof! {
                assert(engine_error(spans@, items@, found as int, spans@.len() - 1));
                assert forall|u: int| 0 <= u < spans.len() implies #[trigger] engine_error(
                    spans@,
                    items@,
                    found as int,
                    u,
                ) by {
                    if u < spans0.len() {
                        assert(engine_error(spans0, items@, found as int, u));
                        assert(spans@[u] == spans0[u]);
                    }
                }
                assert forall|k: int|
                    0 <= k < i + 1 && (#[trigger] items@[k]).kind == ERROR implies exists|u: int|
                    0 <= u < spans.len() && #[trigger] spans@[u] == span(items@[k]) by {
                    if k < i {
                        let u = choose|u: int| 0 <= u < spans0.len() && #[trigger] spans0[u] == span(
                            items@[k],
                        );
                        assert(spans@[u] == spans0[u]);
                    } else {
                        assert(spans@[spans@.len() - 1] == span(items@[k]));
                    }
                }
            };
        }
        i += 1;
    }
    proof_decl! { let ghost unsorted = spans@; }
    spans.sort_unstable();
    proof! {
        assert forall|u: int| 0 <= u < spans.len() implies #[trigger] engine_error(
            spans@,
            items@,
            found as int,
            u,
        ) by {
            assert(spans@.contains(spans@[u]));
            assert(unsorted.to_multiset().count(spans@[u]) > 0);
            assert(unsorted.contains(spans@[u]));
            let w = choose|w: int| 0 <= w < unsorted.len() && unsorted[w] == spans@[u];
            assert(engine_error(unsorted, items@, found as int, w));
        }
        assert forall|k: int|
            0 <= k < found && (#[trigger] items@[k]).kind == ERROR implies exists|u: int|
            0 <= u < spans.len() && #[trigger] spans@[u] == span(items@[k]) by {
            let w = choose|w: int| 0 <= w < unsorted.len() && #[trigger] unsorted[w] == span(items@[k]);
            assert(unsorted.contains(unsorted[w]));
            assert(spans@.to_multiset().count(span(items@[k])) > 0);
            assert(spans@.contains(span(items@[k])));
        }
        assert forall|t: int, u: int| 0 <= t < u < spans.len() implies !before(
            #[trigger] spans@[u],
            #[trigger] spans@[t],
        ) by {
            assert(vstd::std_specs::slice::cmp_le(spans@[t], spans@[u]));
        }
    }
    spans
}

/// The ranges of the engine's errors, sorted, each with the largest end up to it.
#[verus_spec(r => requires found <= items.len(), ensures indexes(r.0@, r.1@, items@, found as int))]
fn index_engine(items: &[Item], found: usize) -> EngineIndex {
    let engine = engine_spans(items, found);
    let reach = reach_of(&engine);
    (engine, reach)
}

/// The engine's diagnostics, all kept: their flags, each identity's count, the hints.
#[verus_spec(r =>
    requires
        found <= items.len(),
        ids_below(items@),
    ensures
        r.0@ == Seq::new(found as nat, |k: int| true),
        kept(r.0@) == Seq::new(found as nat, |k: int| k),
        counts_kept(r.1@, r.0@, items@),
        hints_kept(r.2@, r.0@, items@),
)]
fn keep_engine(items: &[Item], found: usize) -> (Vec<bool>, Vec<usize>, Vec<usize>) {
    let n = items.len();
    let mut keep: Vec<bool> = Vec::with_capacity(n);
    let mut counts: Vec<usize> = vec![0; n];
    let mut hints: Vec<usize> = Vec::new();
    proof! {
        assert forall|x: int| 0 <= x < n implies #[trigger] counts@[x] == count(
            keep@,
            items@,
            x as usize,
        ) by {
        }
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            found <= n == items.len(),
            i <= found,
            ids_below(items@),
            keep@ == Seq::new(i as nat, |k: int| true),
            kept(keep@) == Seq::new(i as nat, |k: int| k),
            counts_kept(counts@, keep@, items@),
            hints_kept(hints@, keep@, items@),
            forall|a: int| 0 <= a < hints.len() ==> #[trigger] hints@[a] < i,
        decreases found - i,
    ))]
    while i < found {
        let x = items[i].id;
        proof! {
            lemma_count(keep@, items@, x);
            lemma_kept_push(keep@, true);
            assert forall|y: int| 0 <= y < n implies count(keep@.push(true), items@, y as usize)
                == #[trigger] counts@[y] + if y == x {
                1nat
            } else {
                0nat
            } by {
                lemma_count_push(keep@, items@, true, y as usize);
            }
        }
        proof_decl! { let ghost keep0 = keep@; }
        keep.push(true);
        counts.set(x, counts[x] + 1);
        proof_decl! { let ghost hints0 = hints@; }
        if items[i].kind == HINT {
            hints.push(i);
        }
        proof! {
            assert(keep@ =~= Seq::new((i + 1) as nat, |k: int| true));
            assert(kept(keep@) =~= Seq::new((i + 1) as nat, |k: int| k));
            assert forall|k: int|
                0 <= k < keep.len() && keep@[k] && (#[trigger] items@[k]).kind == HINT implies exists|
                a: int,
            | 0 <= a < hints.len() && #[trigger] hints@[a] == k by {
                if k == i {
                    assert(hints@[hints.len() - 1] == k);
                } else {
                    assert(keep0[k]);
                    let a = choose|a: int| 0 <= a < hints0.len() && #[trigger] hints0[a] == k;
                    assert(hints@[a] == k);
                }
            }
        }
        i += 1;
    }
    (keep, counts, hints)
}

/// The hints kept that overlap ECS error `j` give way to it: their flags are cleared, and
/// the hint comparisons made returned.
#[expect(
    clippy::too_many_lines,
    reason = "the loop's invariants and their proof"
)]
#[verus_spec(steps =>
    requires
        j == old(keep).len() < items.len(),
        ids_below(items@),
        counts_kept(old(counts)@, old(keep)@, items@),
        hints_kept(old(hints)@, old(keep)@, items@),
    ensures
        final(keep)@ == Seq::new(j as nat, |k: int| old(keep)@[k] && survives(items@, items@[j as int])(k)),
        counts_kept(final(counts)@, final(keep)@, items@),
        hints_kept(final(hints)@, final(keep)@, items@),
)]
fn give_way(
    items: &[Item],
    j: usize,
    keep: &mut Vec<bool>,
    counts: &mut Vec<usize>,
    hints: &mut Vec<usize>,
) -> usize {
    proof_decl! { let ghost keep0 = keep@; }
    proof_decl! { let ghost old_hints = hints@; }
    proof_decl! { let ghost d = items@[j as int]; }
    let (start, end) = (items[j].start, items[j].end);
    let len = hints.len();
    let mut steps = 0usize;
    let mut read = 0;
    let mut write = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            write <= read <= len == hints.len() == old_hints.len(),
            keep.len() == j == keep0.len(),
            j < items.len(),
            d == items@[j as int],
            span(d) == (start, end),
            ids_below(items@),
            counts_kept(counts@, keep@, items@),
            hints_kept(old_hints, keep0, items@),
            forall|a: int| read <= a < len ==> #[trigger] hints@[a] == old_hints[a],
            forall|a: int|
                0 <= a < write ==> #[trigger] hints@[a] < limit(old_hints, read as int, j as int)
                    && keep0[hints@[a] as int] && items@[hints@[a] as int].kind == HINT
                    && !gives_way(items@, hints@[a] as int, d),
            forall|a: int, b: int| 0 <= a < b < write ==> #[trigger] hints@[a] < #[trigger] hints@[b],
            forall|k: int|
                0 <= k < limit(old_hints, read as int, j as int) && keep0[k] && (#[trigger] items@[k]).kind
                    == HINT && !gives_way(items@, k, d) ==> exists|a: int|
                    0 <= a < write && #[trigger] hints@[a] == k,
            forall|k: int|
                0 <= k < j ==> #[trigger] keep@[k] == (keep0[k] && !(gives_way(items@, k, d) && k
                    < limit(old_hints, read as int, j as int))),
        decreases len - read,
    ))]
    while read < len {
        proof_decl! { let ghost hints_r = hints@; }
        proof_decl! { let ghost keep_r = keep@; }
        proof_decl! { let ghost write_r = write; }
        let h = hints[read];
        proof! {
            assert(old_hints[read as int] == h);
            assert(h < j && keep0[h as int] && items@[h as int].kind == HINT);
            assert(limit(old_hints, read as int, j as int) == h);
            assert(h < limit(old_hints, read + 1, j as int)) by {
                if read + 1 < len {
                    assert(old_hints[read as int] < old_hints[read + 1]);
                }
            }
        }
        if steps < usize::MAX {
            steps += 1;
        }
        let (hs, he) = (items[h].start, items[h].end);
        if hs < end && start < he || hs == start && he == end {
            let x = items[h].id;
            proof! {
                assert(keep@[h as int]);
                assert forall|y: int| 0 <= y < items.len() implies count(
                    keep@.update(h as int, false),
                    items@,
                    y as usize,
                ) + if y == x {
                    1nat
                } else {
                    0nat
                } == #[trigger] counts@[y] by {
                    lemma_count_clear(keep@, items@, h as int, y as usize);
                }
                lemma_count(keep@, items@, x);
                assert(items@[h as int].id == x);
                assert(count(keep@, items@, x) > 0);
            }
            keep.set(h, false);
            counts.set(x, counts[x] - 1);
        } else {
            hints.set(write, h);
            write += 1;
        }
        proof! {
            // No hint kept lies strictly between this one and the next.
            assert forall|k: int|
                h < k < limit(old_hints, read + 1, j as int) && keep0[k] implies (#[trigger] items@[k]).kind
                != HINT by {
                if items@[k].kind == HINT {
                    let a = choose|a: int| 0 <= a < len && #[trigger] old_hints[a] == k;
                    if a <= read {
                        assert(old_hints[a] <= old_hints[read as int]) by {
                            if a < read {
                                assert(old_hints[a] < old_hints[read as int]);
                            }
                        }
                    } else if a > read + 1 {
                        assert(old_hints[read + 1] < old_hints[a]);
                    }
                }
            }
            assert forall|k: int| 0 <= k < j implies #[trigger] keep@[k] == (keep0[k] && !(
            gives_way(items@, k, d) && k < limit(old_hints, read + 1, j as int))) by {
                if k != h {
                    assert(keep@[k] == keep_r[k]);
                }
            }
            assert forall|a: int| 0 <= a < write implies #[trigger] hints@[a] < limit(
                old_hints,
                read + 1,
                j as int,
            ) && keep0[hints@[a] as int] && items@[hints@[a] as int].kind == HINT && !gives_way(
                items@,
                hints@[a] as int,
                d,
            ) by {
                if a < write - 1 || hints@.len() == hints_r.len() && write == 0 {
                } else {
                }
            }
            assert forall|k: int|
                0 <= k < limit(old_hints, read + 1, j as int) && keep0[k] && (#[trigger] items@[k]).kind
                    == HINT && !gives_way(items@, k, d) implies exists|a: int|
                0 <= a < write && #[trigger] hints@[a] == k by {
                if k < h {
                    let a = choose|a: int| 0 <= a < write_r && #[trigger] hints_r[a] == k;
                    assert(hints@[a] == k);
                } else {
                    assert(k == h);
                    assert(hints@[write - 1] == k);
                }
            }
        }
        read += 1;
    }
    proof_decl! { let ghost hints_w = hints@; }
    hints.truncate(write);
    proof! {
        assert(keep@ =~= Seq::new(j as nat, |k: int| keep0[k] && survives(items@, d)(k)));
        assert forall|k: int|
            0 <= k < keep.len() && keep@[k] && (#[trigger] items@[k]).kind == HINT implies exists|
            a: int,
        | 0 <= a < hints.len() && #[trigger] hints@[a] == k by {
            let a = choose|a: int| 0 <= a < write && #[trigger] hints_w[a] == k;
            assert(hints@[a] == k);
        }
    }
    steps
}

/// Whether one of `spans` overlaps `(start, end)`, comparing each: for the inverted errors
/// added, which no query makes.
#[verus_spec(r =>
    ensures
        r == exists|t: int| 0 <= t < spans.len() && crosses(#[trigger] spans@[t], (start, end)),
)]
fn crosses_list(spans: &[(u64, u64)], start: u64, end: u64) -> bool {
    let mut t = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            t <= spans.len(),
            forall|u: int| 0 <= u < t ==> !crosses(#[trigger] spans@[u], (start, end)),
        decreases spans.len() - t,
    ))]
    while t < spans.len() {
        let (s, e) = spans[t];
        if s < end && start < e || s == start && e == end {
            proof! { assert(crosses(spans@[t as int], (start, end))); }
            return true;
        }
        t += 1;
    }
    false
}

/// An ECS error that overlaps none added is added in its place: the errors added stay
/// pairwise disjoint, with their ends rising.
#[verus_spec(
    requires
        rising(old(added)@),
        start <= end,
        forall|a: int| 0 <= a < old(added)@.len() ==> !crosses(#[trigger] old(added)@[a], (start, end)),
    ensures
        rising(final(added)@),
        exists|b: int| 0 <= b < final(added)@.len() && #[trigger] final(added)@[b] == (start, end),
        forall|a: int|
            0 <= a < old(added)@.len() ==> exists|b: int|
                0 <= b < final(added)@.len() && #[trigger] final(added)@[b] == #[trigger] old(added)@[a],
        forall|b: int|
            0 <= b < final(added)@.len() ==> #[trigger] final(added)@[b] == (start, end) || exists|
                a: int,
            | 0 <= a < old(added)@.len() && final(added)@[b] == #[trigger] old(added)@[a],
)]
fn add_error(added: &mut Added, start: u64, end: u64) {
    proof_decl! { let ghost old_added = added@; }
    proof! {
        assert forall|t: int, u: int| 0 <= t < u < old_added.len() implies !before(
            #[trigger] old_added[u],
            #[trigger] old_added[t],
        ) by {
            assert(before(old_added[t], old_added[u]));
        }
        assert forall|t: int| 0 <= t < old_added.len() implies #[trigger] old_added[t] != (
            start,
            end,
        ) by {
            assert(!crosses(old_added[t], (start, end)));
        }
    }
    added.insert((start, end));
    proof! {
        let q = choose|q: int|
            0 <= q <= old_added.len() && (forall|t: int|
                0 <= t < q ==> before(#[trigger] old_added[t], (start, end))) && (forall|t: int|
                q <= t < old_added.len() ==> !before(#[trigger] old_added[t], (start, end)))
                && added@ == old_added.insert(q, (start, end));
        lemma_rising_insert(old_added, q, (start, end));
        lemma_insert_members(old_added, q, (start, end));
    };
}

/// The first half of a turn for ECS diagnostic `j`: an error is dropped when a kept error
/// overlaps it, else the hints it overlaps give way to it.
#[expect(
    clippy::too_many_arguments,
    reason = "the merge's state, apart for the proof"
)]
#[verus_spec(r =>
    with
        Ghost(found): Ghost<usize>
    requires
        found <= j < items.len(),
        old(keep).len() == j,
        ids_below(items@),
        forall|k: int| 0 <= k < found && (#[trigger] items@[k]).kind == ERROR ==> old(keep)@[k],
        indexes(engine@, reach@, items@, found as int),
        rising(added@),
        adds(added@ + inverted@, old(keep)@, items@, found as int),
        hints_kept(old(hints)@, old(keep)@, items@),
        counts_kept(old(counts)@, old(keep)@, items@),
    ensures
        final(keep).len() == j,
        r.0 == (items@[j as int].kind == ERROR && exists|t: int|
            0 <= t < kept(old(keep)@).len() && #[trigger] blocks(
                items@,
                kept(old(keep)@)[t],
                items@[j as int],
            )),
        kept(final(keep)@) == if items@[j as int].kind == ERROR && !r.0 {
            kept(old(keep)@).filter(survives(items@, items@[j as int]))
        } else {
            kept(old(keep)@)
        },
        items@[j as int].kind == ERROR && !r.0 ==> forall|a: int|
            0 <= a < added@.len() ==> !crosses(#[trigger] added@[a], span(items@[j as int])),
        forall|k: int| 0 <= k < found && (#[trigger] items@[k]).kind == ERROR ==> final(keep)@[k],
        adds(added@ + inverted@, final(keep)@, items@, found as int),
        hints_kept(final(hints)@, final(keep)@, items@),
        counts_kept(final(counts)@, final(keep)@, items@),
)]
fn yield_to(
    items: &[Item],
    j: usize,
    engine: &[(u64, u64)],
    reach: &[u64],
    added: &Added,
    inverted: &[(u64, u64)],
    keep: &mut Vec<bool>,
    counts: &mut Vec<usize>,
    hints: &mut Vec<usize>,
) -> (bool, usize) {
    proof_decl! { let ghost s = kept(keep@); }
    proof_decl! { let ghost d = items@[j as int]; }
    if items[j].kind != ERROR {
        return (false, 0);
    }
    let (start, end) = (items[j].start, items[j].end);
    proof_decl! { let ghost all_added = added@ + inverted@; }
    proof! {
        lemma_blocked(items@, found as int, keep@, engine@, reach@, all_added, d);
        lemma_concat_cross(added@, inverted@, (start, end));
    }
    if crosses_engine(engine, reach, start, end)
        || crosses_added(added, start, end)
        || crosses_list(inverted, start, end)
    {
        return (true, 0);
    }
    proof_decl! { let ghost keep0 = keep@; }
    let steps = give_way(items, j, keep, counts, hints);
    proof! {
        lemma_kept_filter(keep0, survives(items@, d));
        assert forall|k: int| 0 <= k < found && (#[trigger] items@[k]).kind == ERROR implies keep@[k] by {
            assert(keep0[k]);
        }
        assert forall|k: int|
            found <= k < keep.len() && keep@[k] && (#[trigger] items@[k]).kind == ERROR implies exists|
            a: int,
        | 0 <= a < all_added.len() && #[trigger] all_added[a] == span(items@[k]) by {
            assert(keep0[k]);
        }
        assert forall|a: int| 0 <= a < all_added.len() implies #[trigger] ecs_error(
            all_added,
            keep@,
            items@,
            found as int,
            a,
        ) by {
            assert(ecs_error(all_added, keep0, items@, found as int, a));
            let k = choose|k: int|
                found <= k < keep0.len() && keep0[k] && items@[k].kind == ERROR && #[trigger] items@[k].start
                    == all_added[a].0 && items@[k].end == all_added[a].1;
            assert(keep@[k]);
        }
    }
    (false, steps)
}

/// The second half of a turn for ECS diagnostic `j`: unless it is `blocked`, it is added
/// when no diagnostic kept has its code, range and message.
#[expect(
    clippy::too_many_arguments,
    reason = "the merge's state, apart for the proof"
)]
#[verus_spec(
    with
        Ghost(found): Ghost<usize>
    requires
        found <= j < items.len(),
        old(keep).len() == j,
        ids_below(items@),
        blocked ==> items@[j as int].kind == ERROR,
        items@[j as int].kind == ERROR && !blocked ==> forall|a: int|
            0 <= a < old(added)@.len() ==> !crosses(#[trigger] old(added)@[a], span(items@[j as int])),
        forall|k: int| 0 <= k < found && (#[trigger] items@[k]).kind == ERROR ==> old(keep)@[k],
        rising(old(added)@),
        adds(old(added)@ + old(inverted)@, old(keep)@, items@, found as int),
        hints_kept(old(hints)@, old(keep)@, items@),
        counts_kept(old(counts)@, old(keep)@, items@),
    ensures
        final(keep).len() == j + 1,
        kept(final(keep)@) == if blocked || has_id(items@, kept(old(keep)@), items@[j as int].id) {
            kept(old(keep)@)
        } else {
            kept(old(keep)@).push(j as int)
        },
        forall|k: int| 0 <= k < found && (#[trigger] items@[k]).kind == ERROR ==> final(keep)@[k],
        rising(final(added)@),
        adds(final(added)@ + final(inverted)@, final(keep)@, items@, found as int),
        hints_kept(final(hints)@, final(keep)@, items@),
        counts_kept(final(counts)@, final(keep)@, items@),
)]
fn add_one(
    items: &[Item],
    j: usize,
    blocked: bool,
    keep: &mut Vec<bool>,
    counts: &mut Vec<usize>,
    hints: &mut Vec<usize>,
    added: &mut Added,
    inverted: &mut Vec<(u64, u64)>,
) {
    let kind = items[j].kind;
    let id = items[j].id;
    proof! {
        lemma_has_id(keep@, items@, id);
    }
    proof_decl! { let ghost keep1 = keep@; }
    proof_decl! { let ghost added1 = added@; }
    proof_decl! { let ghost inverted1 = inverted@; }
    proof_decl! { let ghost hints1 = hints@; }
    proof_decl! { let ghost counts1 = counts@; }
    let add = !blocked && counts[id] == 0;
    proof! {
        lemma_kept_push(keep1, add);
        lemma_counts_push(counts1, keep1, items@, add);
    }
    keep.push(add);
    if add {
        counts.set(id, 1);
    }
    if add && kind == ERROR {
        let (start, end) = (items[j].start, items[j].end);
        if start <= end {
            add_error(added, start, end);
            proof! {
                lemma_concat_grow(added1, added@, inverted1, (start, end));
                lemma_adds_error(added1 + inverted1, added@ + inverted@, keep1, items@, found as int);
                lemma_hints_keep(hints1, keep1, items@, add);
            };
        } else {
            // Inverted, its end before its start: not in the ordered set, whose probe relies on
            // rising ends, but compared one by one (none comes from a query).
            inverted.push((start, end));
            proof! {
                lemma_push_grow(added1, inverted1, (start, end));
                lemma_adds_error(added1 + inverted1, added@ + inverted@, keep1, items@, found as int);
                lemma_hints_keep(hints1, keep1, items@, add);
            };
        }
    } else if add && kind == HINT {
        hints.push(j);
        proof! {
            lemma_adds_keep(added1 + inverted1, keep1, items@, found as int, add);
            lemma_hints_hint(hints1, keep1, items@);
        };
    } else {
        proof! {
            lemma_adds_keep(added1 + inverted1, keep1, items@, found as int, add);
            lemma_hints_keep(hints1, keep1, items@, add);
        };
    }
}

/// One turn of `merge_pairwise`'s loop, for ECS diagnostic `j`, on the indexes.
#[expect(
    clippy::too_many_arguments,
    reason = "the merge's state, apart for the proof"
)]
#[verus_spec(steps =>
    with
        Ghost(found): Ghost<usize>
    requires
        found <= j < items.len(),
        old(keep).len() == j,
        ids_below(items@),
        forall|k: int| 0 <= k < found && (#[trigger] items@[k]).kind == ERROR ==> old(keep)@[k],
        indexes(engine@, reach@, items@, found as int),
        rising(old(added)@),
        adds(old(added)@ + old(inverted)@, old(keep)@, items@, found as int),
        hints_kept(old(hints)@, old(keep)@, items@),
        counts_kept(old(counts)@, old(keep)@, items@),
    ensures
        final(keep).len() == j + 1,
        kept(final(keep)@) == step(items@, kept(old(keep)@), j as int),
        forall|k: int| 0 <= k < found && (#[trigger] items@[k]).kind == ERROR ==> final(keep)@[k],
        rising(final(added)@),
        adds(final(added)@ + final(inverted)@, final(keep)@, items@, found as int),
        hints_kept(final(hints)@, final(keep)@, items@),
        counts_kept(final(counts)@, final(keep)@, items@),
)]
fn merge_one(
    items: &[Item],
    j: usize,
    engine: &[(u64, u64)],
    reach: &[u64],
    keep: &mut Vec<bool>,
    counts: &mut Vec<usize>,
    hints: &mut Vec<usize>,
    added: &mut Added,
    inverted: &mut Vec<(u64, u64)>,
) -> usize {
    proof_with! { Ghost(found) }
    let (blocked, steps) = yield_to(
        items, j, engine, reach, added, inverted, keep, counts, hints,
    );
    proof_with! { Ghost(found) }
    add_one(items, j, blocked, keep, counts, hints, added, inverted);
    steps
}

/// `merge`'s kernel: which of `items` (the engine's `found` diagnostics, then the ECS ones) it
/// keeps, with the hint comparisons it made: exactly those `merge_pairwise` keeps.
#[verus_spec(r =>
    requires
        found <= items.len(),
        ids_below(items@),
    ensures
        r.0@.len() == items.len(),
        kept(r.0@) == pairwise(items@, found as int, items.len() as int),
)]
pub(crate) fn merge_kept(items: &[Item], found: usize) -> (Vec<bool>, usize) {
    let (engine, reach) = index_engine(items, found);
    let n = items.len();
    let (mut keep, mut counts, mut hints) = keep_engine(items, found);
    let mut added = Added::new();
    let mut inverted: Vec<(u64, u64)> = Vec::new();
    proof! {
        assert(added@ + inverted@ =~= Seq::<(u64, u64)>::empty());
    }
    let mut steps = 0usize;
    let mut j = found;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            found <= j <= n == items.len(),
            keep.len() == j,
            kept(keep@) == pairwise(items@, found as int, j as int),
            ids_below(items@),
            forall|k: int| 0 <= k < found && (#[trigger] items@[k]).kind == ERROR ==> keep@[k],
            indexes(engine@, reach@, items@, found as int),
            rising(added@),
            adds(added@ + inverted@, keep@, items@, found as int),
            hints_kept(hints@, keep@, items@),
            counts_kept(counts@, keep@, items@),
        decreases n - j,
    ))]
    while j < n {
        proof_with! { Ghost(found) }
        let more = merge_one(
            items,
            j,
            &engine,
            &reach,
            &mut keep,
            &mut counts,
            &mut hints,
            &mut added,
            &mut inverted,
        );
        steps = steps.saturating_add(more);
        j += 1;
    }
    (keep, steps)
}

/// A hash table of the numbers given to identities, read as the map it is. Trusted
/// (docs/internal/proofs.md): `std::collections::HashMap` finds what was stored under an equal
/// key.
#[verus_verify(external_body, reject_recursive_types(K))]
pub(crate) struct Table<K> {
    map: HashMap<K, usize>,
}

#[verus_verify]
impl<K: std::hash::Hash + Eq> Table<K> {
    /// An empty table, with room for `n` keys.
    #[verus_verify(external_body)]
    #[verus_spec(r => ensures r@ == Map::<K, usize>::empty())]
    fn with_capacity(n: usize) -> Self {
        Table {
            map: HashMap::with_capacity(n),
        }
    }

    /// The number stored under `k`, or else `v`, stored under `k`: one look-up (the entry
    /// API).
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        ensures
            old(self)@.contains_key(k) ==> r == old(self)@[k] && final(self)@ == old(self)@,
            !old(self)@.contains_key(k) ==> r == v && final(self)@ == old(self)@.insert(k, v),
    )]
    fn intern(&mut self, k: K, v: usize) -> usize {
        *self.map.entry(k).or_insert(v)
    }
}

/// Each entry's identity numbered as it first appears.
#[verus_spec(ids => ensures numbers(entries@, ids@))]
fn number<K: std::hash::Hash + Eq + Copy>(entries: &[(u8, u64, u64, K)]) -> Vec<usize> {
    let n = entries.len();
    let mut table: Table<(u64, u64, K)> = Table::with_capacity(n);
    let mut ids: Vec<usize> = Vec::with_capacity(n);
    let mut next: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n == entries.len(),
            ids.len() <= n,
            next <= ids.len(),
            forall|x: (u64, u64, K)| #[trigger] table@.contains_key(x) ==> table@[x] < next,
            forall|x: (u64, u64, K), y: (u64, u64, K)|
                #![trigger table@[x], table@[y]]
                table@.contains_key(x) && table@.contains_key(y) && x != y ==> table@[x] != table@[y],
            forall|i: int|
                0 <= i < ids.len() ==> #[trigger] table@.contains_key(ident(entries@[i]))
                    && ids@[i] == table@[ident(entries@[i])],
        decreases n - ids.len(),
    ))]
    while ids.len() < n {
        let i = ids.len();
        let e = entries[i];
        let k = (e.1, e.2, e.3);
        proof! { assert(k == ident(entries@[i as int])); }
        proof_decl! { let ghost before = table@; }
        let id = table.intern(k, next);
        proof! {
            assert forall|i2: int| 0 <= i2 < ids.len() implies #[trigger] table@.contains_key(
                ident(entries@[i2]),
            ) && ids@[i2] == table@[ident(entries@[i2])] by {
                assert(before.contains_key(ident(entries@[i2])));
                if !before.contains_key(k) {
                    assert(ident(entries@[i2]) != k);
                }
            }
        }
        if id == next {
            proof! {
                assert(!before.contains_key(k)) by {
                    if before.contains_key(k) {
                        assert(before[k] < next);
                    }
                }
            }
            next += 1;
        }
        proof_decl! { let ghost ids0 = ids@; }
        ids.push(id);
        proof! {
            assert(table@.contains_key(k) && table@[k] == id);
            assert forall|i2: int| 0 <= i2 < ids.len() implies #[trigger] table@.contains_key(
                ident(entries@[i2]),
            ) && ids@[i2] == table@[ident(entries@[i2])] by {
                if i2 < i {
                    assert(ids@[i2] == ids0[i2]);
                    assert(table@.contains_key(ident(entries@[i2])));
                    assert(ids0[i2] == table@[ident(entries@[i2])]);
                } else {
                    assert(ident(entries@[i2]) == k);
                    assert(ids@[i2] == id);
                }
            }
        };
    }
    proof! {
        assert forall|i: int| 0 <= i < ids.len() implies #[trigger] ids@[i] < ids.len() by {
            assert(table@.contains_key(ident(entries@[i])));
        }
        assert forall|i: int, j: int|
            #![trigger ids@[i], ids@[j]]
            0 <= i < ids.len() && 0 <= j < ids.len() implies ((ids@[i] == ids@[j]) == (ident(
                entries@[i],
            ) == ident(entries@[j]))) by {
            assert(table@.contains_key(ident(entries@[i])));
            assert(table@.contains_key(ident(entries@[j])));
            if ident(entries@[i]) != ident(entries@[j]) {
                assert(table@[ident(entries@[i])] != table@[ident(entries@[j])]);
            }
        }
    }
    ids
}

/// `merge` on what it reads of each diagnostic (`entries`: the engine's `found`, then the ECS
/// ones): which it keeps, with the hint comparisons it made. Exactly those `merge_pairwise`
/// keeps, two diagnostics being the same exactly when their identities are equal. Total:
/// nothing falls back to the pairwise merge.
#[verus_spec(r =>
    ensures
        r.0.len() == entries.len(),
        found <= entries.len() ==> exists|ids: Seq<usize>|
            #[trigger] numbers(entries@, ids) && kept(r.0@) == pairwise(
                items_of(entries@, ids),
                found as int,
                entries.len() as int,
            ),
)]
pub(crate) fn merge_entries<K: std::hash::Hash + Eq + Copy>(
    entries: &[(u8, u64, u64, K)],
    found: usize,
) -> (Vec<bool>, usize) {
    let n = entries.len();
    let at = if found > n { n } else { found };
    let ids = number(entries);
    let mut items: Vec<Item> = Vec::with_capacity(n);
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n == entries.len() == ids.len(),
            items.len() <= n,
            forall|i: int|
                0 <= i < items.len() ==> #[trigger] items@[i] == items_of(entries@, ids@)[i],
        decreases n - items.len(),
    ))]
    while items.len() < n {
        let i = items.len();
        let e = entries[i];
        items.push(Item {
            kind: e.0,
            id: ids[i],
            start: e.1,
            end: e.2,
        });
    }
    proof! {
        assert(items@ =~= items_of(entries@, ids@));
        assert forall|k: int| 0 <= k < items.len() implies (#[trigger] items@[k]).id < items.len() by {
            assert(ids@[k] < ids.len());
        }
    }
    let r = merge_kept(&items, at);
    proof! {
        if found <= n {
            assert(numbers(entries@, ids@));
        }
    }
    r
}

// The contract: what the code above is proved against. Ghost only, erased from a normal build.
verus! {

/// `key` orders positions as `(line, character)` does.
proof fn lemma_key_order(a: (u32, u32), b: (u32, u32))
    ensures
        (a.0 as int * 0x1_0000_0000 + (a.1 as int) < b.0 as int * 0x1_0000_0000 + (b.1 as int)) == (
        a.0 < b.0 || a.0 == b.0 && a.1 < b.1),
        (a.0 as int * 0x1_0000_0000 + (a.1 as int) == b.0 as int * 0x1_0000_0000 + (b.1 as int))
            == (a == b),
{
    assert(a.0 < b.0 ==> a.0 as int * 0x1_0000_0000 + 0x1_0000_0000 <= b.0 as int * 0x1_0000_0000)
        by (nonlinear_arith);
    assert(b.0 < a.0 ==> b.0 as int * 0x1_0000_0000 + 0x1_0000_0000 <= a.0 as int * 0x1_0000_0000)
        by (nonlinear_arith);
}

/// A diagnostic's range, `(start, end)`.
pub(crate) open spec fn span(d: Item) -> (u64, u64) {
    (d.start, d.end)
}

/// `overlaps`: the ranges share a position, or are the same range.
pub(crate) open spec fn crosses(a: (u64, u64), b: (u64, u64)) -> bool {
    a.0 < b.1 && b.0 < a.1 || a == b
}

/// `a` comes before `b` by start, then end.
pub(crate) open spec fn before(a: (u64, u64), b: (u64, u64)) -> bool {
    a.0 < b.0 || a.0 == b.0 && a.1 < b.1
}

/// Diagnostic `i` is an error overlapping `d`: `d`, an error, is not added.
pub(crate) open spec fn blocks(all: Seq<Item>, i: int, d: Item) -> bool {
    all[i].kind == ERROR && crosses(span(all[i]), span(d))
}

/// Diagnostic `i` is a hint overlapping `d`: it gives way to `d`, an error.
pub(crate) open spec fn gives_way(all: Seq<Item>, i: int, d: Item) -> bool {
    all[i].kind == HINT && crosses(span(all[i]), span(d))
}

/// The diagnostics an error `d` keeps: all but the hints it overlaps.
pub(crate) open spec fn survives(all: Seq<Item>, d: Item) -> spec_fn(int) -> bool {
    |i: int| !gives_way(all, i, d)
}

/// One of the diagnostics `s` has the identity `x` (code, range and message).
pub(crate) open spec fn has_id(all: Seq<Item>, s: Seq<int>, x: usize) -> bool {
    exists|t: int| 0 <= t < s.len() && #[trigger] all[s[t]].id == x
}

/// `merge_pairwise`'s loop body for diagnostic `j`, over the positions in `all` of the
/// diagnostics found so far: an error overlapping a found error is dropped, else it removes
/// the hints it overlaps; then it is added unless one with its code, range and message is there.
pub(crate) open spec fn step(all: Seq<Item>, s: Seq<int>, j: int) -> Seq<int> {
    let d = all[j];
    if d.kind == ERROR && exists|t: int| 0 <= t < s.len() && #[trigger] blocks(all, s[t], d) {
        s
    } else {
        let kept = if d.kind == ERROR {
            s.filter(survives(all, d))
        } else {
            s
        };
        if has_id(all, kept, d.id) {
            kept
        } else {
            kept.push(j)
        }
    }
}

/// `merge_pairwise`, as positions in `all`: the first `found` are the engine's diagnostics,
/// the ones from `found` to `n` the ECS ones, merged in turn.
pub(crate) open spec fn pairwise(all: Seq<Item>, found: int, n: int) -> Seq<int>
    decreases n - found,
{
    if n <= found {
        Seq::new(found as nat, |i: int| i)
    } else {
        step(all, pairwise(all, found, n - 1), n - 1)
    }
}

/// The positions whose flag is set, in order.
pub(crate) open spec fn kept(keep: Seq<bool>) -> Seq<int>
    decreases keep.len(),
{
    if keep.len() == 0 {
        Seq::empty()
    } else {
        let rest = kept(keep.drop_last());
        if keep.last() {
            rest.push(keep.len() - 1)
        } else {
            rest
        }
    }
}

/// How many diagnostics whose flag is set have the identity `x`.
pub(crate) open spec fn count(keep: Seq<bool>, all: Seq<Item>, x: usize) -> nat
    decreases keep.len(),
{
    if keep.len() == 0 {
        0
    } else {
        count(keep.drop_last(), all, x) + if keep.last() && all[keep.len() - 1].id == x {
            1nat
        } else {
            0nat
        }
    }
}

/// Spans in order, by start then end.
pub(crate) open spec fn ordered(spans: Seq<(u64, u64)>) -> bool {
    forall|t: int, u: int|
        0 <= t < u < spans.len() ==> !before(#[trigger] spans[u], #[trigger] spans[t])
}

/// The errors `merge` has added: in order by start then end, pairwise disjoint (none overlaps
/// another), none inverted, and so with their ends rising: the last to start before a
/// position is the one that reaches furthest.
pub(crate) open spec fn rising(spans: Seq<(u64, u64)>) -> bool {
    &&& forall|t: int| 0 <= t < spans.len() ==> (#[trigger] spans[t]).0 <= spans[t].1
    &&& forall|t: int, u: int|
        0 <= t < u < spans.len() ==> {
            &&& before(#[trigger] spans[t], #[trigger] spans[u])
            &&& !crosses(spans[t], spans[u])
            &&& spans[t].1 <= spans[u].1
        }
}

/// The positions `kept` reads are those whose flag is set, rising.
proof fn lemma_kept(keep: Seq<bool>)
    ensures
        forall|t: int|
            0 <= t < kept(keep).len() ==> 0 <= #[trigger] kept(keep)[t] < keep.len() && keep[kept(
                keep,
            )[t]],
        forall|i: int|
            0 <= i < keep.len() && keep[i] ==> exists|t: int|
                0 <= t < kept(keep).len() && #[trigger] kept(keep)[t] == i,
        forall|t: int, u: int|
            0 <= t < u < kept(keep).len() ==> #[trigger] kept(keep)[t] < #[trigger] kept(keep)[u],
    decreases keep.len(),
{
    if keep.len() > 0 {
        let rest = keep.drop_last();
        lemma_kept(rest);
        assert forall|i: int| 0 <= i < keep.len() && keep[i] implies exists|t: int|
            0 <= t < kept(keep).len() && #[trigger] kept(keep)[t] == i by {
            if i < keep.len() - 1 {
                assert(rest[i]);
                let t = choose|t: int| 0 <= t < kept(rest).len() && #[trigger] kept(rest)[t] == i;
                assert(kept(keep)[t] == i);
            } else {
                assert(kept(keep)[kept(keep).len() - 1] == i);
            }
        }
    }
}

/// A flag added at the end adds its position when set.
proof fn lemma_kept_push(keep: Seq<bool>, b: bool)
    ensures
        kept(keep.push(b)) == if b {
            kept(keep).push(keep.len() as int)
        } else {
            kept(keep)
        },
{
    assert(keep.push(b).drop_last() =~= keep);
}

/// Filtering the positions kept clears the flags of those filtered out.
proof fn lemma_kept_filter(keep: Seq<bool>, pred: spec_fn(int) -> bool)
    ensures
        kept(keep).filter(pred) == kept(Seq::new(keep.len(), |i: int| keep[i] && pred(i))),
    decreases keep.len(),
{
    reveal(Seq::filter);
    let cleared = Seq::new(keep.len(), |i: int| keep[i] && pred(i));
    if keep.len() == 0 {
        assert(cleared =~= Seq::<bool>::empty());
    } else {
        let rest = keep.drop_last();
        let x = keep.len() - 1;
        lemma_kept_filter(rest, pred);
        assert(cleared.drop_last() =~= Seq::new(rest.len(), |i: int| rest[i] && pred(i)));
        assert(cleared.last() == (keep.last() && pred(x)));
        let k = kept(rest);
        if keep.last() {
            assert(k.push(x).drop_last() =~= k);
            assert(k.push(x).filter(pred) == if pred(x) {
                k.filter(pred).push(x)
            } else {
                k.filter(pred)
            });
        }
    }
}

/// A count is above zero exactly when a flagged diagnostic has the identity, and is at most
/// the number of flags.
proof fn lemma_count(keep: Seq<bool>, all: Seq<Item>, x: usize)
    requires
        keep.len() <= all.len(),
    ensures
        count(keep, all, x) <= keep.len(),
        (count(keep, all, x) > 0) == exists|i: int|
            0 <= i < keep.len() && keep[i] && #[trigger] all[i].id == x,
    decreases keep.len(),
{
    if keep.len() > 0 {
        let rest = keep.drop_last();
        lemma_count(rest, all, x);
        if count(rest, all, x) > 0 {
            let i = choose|i: int| 0 <= i < rest.len() && rest[i] && #[trigger] all[i].id == x;
            assert(keep[i]);
        }
        if exists|i: int| 0 <= i < keep.len() && keep[i] && #[trigger] all[i].id == x {
            let i = choose|i: int| 0 <= i < keep.len() && keep[i] && #[trigger] all[i].id == x;
            if i < rest.len() {
                assert(rest[i]);
            }
        }
    }
}

/// A flag added at the end counts once for its identity.
proof fn lemma_count_push(keep: Seq<bool>, all: Seq<Item>, b: bool, x: usize)
    ensures
        count(keep.push(b), all, x) == count(keep, all, x) + if b && all[keep.len() as int].id
            == x {
            1nat
        } else {
            0nat
        },
{
    assert(keep.push(b).drop_last() =~= keep);
}

/// Clearing a set flag takes one from its identity's count.
proof fn lemma_count_clear(keep: Seq<bool>, all: Seq<Item>, h: int, x: usize)
    requires
        0 <= h < keep.len(),
        keep[h],
    ensures
        count(keep.update(h, false), all, x) + if all[h].id == x {
            1nat
        } else {
            0nat
        } == count(keep, all, x),
    decreases keep.len(),
{
    let cleared = keep.update(h, false);
    if h < keep.len() - 1 {
        assert(cleared.drop_last() =~= keep.drop_last().update(h, false));
        lemma_count_clear(keep.drop_last(), all, h, x);
    } else {
        assert(cleared.drop_last() =~= keep.drop_last());
    }
}

/// The spans before `p` start before `end`, those from `p` on do not.
pub(crate) open spec fn split_before(spans: Seq<(u64, u64)>, end: u64, p: int) -> bool {
    &&& 0 <= p <= spans.len()
    &&& forall|t: int| 0 <= t < p ==> (#[trigger] spans[t]).0 < end
    &&& forall|t: int| p <= t < spans.len() ==> (#[trigger] spans[t]).0 >= end
}

/// The spans an `Added` holds, in its order.
pub(crate) uninterp spec fn added_view(a: &Added) -> Seq<(u64, u64)>;

impl View for Added {
    type V = Seq<(u64, u64)>;

    closed spec fn view(&self) -> Seq<(u64, u64)> {
        added_view(self)
    }
}

/// Every identity is below the number of diagnostics.
pub(crate) open spec fn ids_below(all: Seq<Item>) -> bool {
    forall|k: int| 0 <= k < all.len() ==> (#[trigger] all[k]).id < all.len()
}

/// `engine` holds the ranges of the engine's errors (among the first `found` diagnostics),
/// ordered, and `reach` the largest end up to each.
pub(crate) open spec fn indexes(
    engine: Seq<(u64, u64)>,
    reach: Seq<u64>,
    all: Seq<Item>,
    found: int,
) -> bool {
    &&& found <= all.len()
    &&& ordered(engine)
    &&& reaches(engine, reach)
    &&& forall|u: int| 0 <= u < engine.len() ==> #[trigger] engine_error(engine, all, found, u)
    &&& forall|k: int|
        0 <= k < found && (#[trigger] all[k]).kind == ERROR ==> exists|u: int|
            0 <= u < engine.len() && #[trigger] engine[u] == span(all[k])
}

/// Range `u` of `engine` is that of one of the engine's errors.
pub(crate) open spec fn engine_error(
    engine: Seq<(u64, u64)>,
    all: Seq<Item>,
    found: int,
    u: int,
) -> bool {
    exists|k: int|
        0 <= k < found && all[k].kind == ERROR && #[trigger] all[k].start == engine[u].0
            && all[k].end == engine[u].1
}

/// Range `a` of `added` is that of an ECS error kept.
pub(crate) open spec fn ecs_error(
    added: Seq<(u64, u64)>,
    keep: Seq<bool>,
    all: Seq<Item>,
    found: int,
    a: int,
) -> bool {
    exists|k: int|
        found <= k < keep.len() && keep[k] && all[k].kind == ERROR && #[trigger] all[k].start
            == added[a].0 && all[k].end == added[a].1
}

/// `added` holds the ranges of the ECS errors kept.
pub(crate) open spec fn adds(
    added: Seq<(u64, u64)>,
    keep: Seq<bool>,
    all: Seq<Item>,
    found: int,
) -> bool {
    &&& forall|k: int|
        found <= k < keep.len() && keep[k] && (#[trigger] all[k]).kind == ERROR ==> exists|a: int|
            0 <= a < added.len() && #[trigger] added[a] == span(all[k])
    &&& forall|a: int| 0 <= a < added.len() ==> #[trigger] ecs_error(added, keep, all, found, a)
}

/// `hints` holds the positions of the hints kept, rising.
pub(crate) open spec fn hints_kept(hints: Seq<usize>, keep: Seq<bool>, all: Seq<Item>) -> bool {
    &&& forall|a: int|
        0 <= a < hints.len() ==> hints[a] < keep.len() && keep[#[trigger] hints[a] as int]
            && all[hints[a] as int].kind == HINT
    &&& forall|a: int, b: int|
        0 <= a < b < hints.len() ==> #[trigger] hints[a] < #[trigger] hints[b]
    &&& forall|k: int|
        0 <= k < keep.len() && keep[k] && (#[trigger] all[k]).kind == HINT ==> exists|a: int|
            0 <= a < hints.len() && #[trigger] hints[a] == k
}

/// `counts` holds how many diagnostics kept have each identity.
pub(crate) open spec fn counts_kept(counts: Seq<usize>, keep: Seq<bool>, all: Seq<Item>) -> bool {
    &&& counts.len() == all.len()
    &&& forall|x: int|
        0 <= x < counts.len() ==> #[trigger] counts[x] == count(keep, all, x as usize)
}

/// A diagnostic kept has identity `x` exactly when its count is above zero.
proof fn lemma_has_id(keep: Seq<bool>, all: Seq<Item>, x: usize)
    requires
        keep.len() <= all.len(),
    ensures
        has_id(all, kept(keep), x) == (count(keep, all, x) > 0),
{
    lemma_kept(keep);
    lemma_count(keep, all, x);
    let s = kept(keep);
    if has_id(all, s, x) {
        let t = choose|t: int| 0 <= t < s.len() && #[trigger] all[s[t]].id == x;
        assert(keep[s[t]]);
    }
    if count(keep, all, x) > 0 {
        let k = choose|k: int| 0 <= k < keep.len() && keep[k] && #[trigger] all[k].id == x;
        let t = choose|t: int| 0 <= t < s.len() && #[trigger] s[t] == k;
        assert(all[s[t]].id == x);
    }
}

/// An error kept overlaps `d` exactly when a flagged error does.
proof fn lemma_blocked_kept(all: Seq<Item>, keep: Seq<bool>, d: Item)
    requires
        keep.len() <= all.len(),
    ensures
        (exists|t: int| 0 <= t < kept(keep).len() && #[trigger] blocks(all, kept(keep)[t], d)) == (
        exists|k: int| 0 <= k < keep.len() && keep[k] && #[trigger] blocks(all, k, d)),
{
    lemma_kept(keep);
    let s = kept(keep);
    if exists|k: int| 0 <= k < keep.len() && keep[k] && #[trigger] blocks(all, k, d) {
        let k = choose|k: int| 0 <= k < keep.len() && keep[k] && #[trigger] blocks(all, k, d);
        let t = choose|t: int| 0 <= t < s.len() && #[trigger] s[t] == k;
        assert(blocks(all, s[t], d));
    }
}

/// One of the engine's errors overlaps `d` exactly when one of their ranges does.
proof fn lemma_blocked_engine(all: Seq<Item>, found: int, engine: Seq<(u64, u64)>, d: Item)
    requires
        found <= all.len(),
        forall|u: int| 0 <= u < engine.len() ==> #[trigger] engine_error(engine, all, found, u),
        forall|k: int|
            0 <= k < found && (#[trigger] all[k]).kind == ERROR ==> exists|u: int|
                0 <= u < engine.len() && #[trigger] engine[u] == span(all[k]),
    ensures
        (exists|u: int| 0 <= u < engine.len() && crosses(#[trigger] engine[u], span(d))) == (exists|
            k: int,
        |
            0 <= k < found && #[trigger] blocks(all, k, d)),
{
    if exists|u: int| 0 <= u < engine.len() && crosses(#[trigger] engine[u], span(d)) {
        let u = choose|u: int| 0 <= u < engine.len() && crosses(#[trigger] engine[u], span(d));
        assert(engine_error(engine, all, found, u));
        let k = choose|k: int|
            0 <= k < found && all[k].kind == ERROR && #[trigger] all[k].start == engine[u].0
                && all[k].end == engine[u].1;
        assert(blocks(all, k, d));
    }
    if exists|k: int| 0 <= k < found && #[trigger] blocks(all, k, d) {
        let k = choose|k: int| 0 <= k < found && #[trigger] blocks(all, k, d);
        let u = choose|u: int| 0 <= u < engine.len() && #[trigger] engine[u] == span(all[k]);
        assert(crosses(engine[u], span(d)));
    }
}

/// One of the ECS errors kept overlaps `d` exactly when one of the ranges added does.
proof fn lemma_blocked_added(
    all: Seq<Item>,
    found: int,
    keep: Seq<bool>,
    added: Seq<(u64, u64)>,
    d: Item,
)
    requires
        keep.len() <= all.len(),
        adds(added, keep, all, found),
    ensures
        (exists|a: int| 0 <= a < added.len() && crosses(#[trigger] added[a], span(d))) == (exists|
            k: int,
        |
            found <= k < keep.len() && keep[k] && #[trigger] blocks(all, k, d)),
{
    if exists|a: int| 0 <= a < added.len() && crosses(#[trigger] added[a], span(d)) {
        let a = choose|a: int| 0 <= a < added.len() && crosses(#[trigger] added[a], span(d));
        assert(ecs_error(added, keep, all, found, a));
        let k = choose|k: int|
            found <= k < keep.len() && keep[k] && all[k].kind == ERROR && #[trigger] all[k].start
                == added[a].0 && all[k].end == added[a].1;
        assert(blocks(all, k, d));
    }
    if exists|k: int| found <= k < keep.len() && keep[k] && #[trigger] blocks(all, k, d) {
        let k = choose|k: int| found <= k < keep.len() && keep[k] && #[trigger] blocks(all, k, d);
        let a = choose|a: int| 0 <= a < added.len() && #[trigger] added[a] == span(all[k]);
        assert(crosses(added[a], span(d)));
    }
}

/// An error is dropped exactly when a kept error overlaps it: an engine error (all are kept)
/// or an ECS error added.
proof fn lemma_blocked(
    all: Seq<Item>,
    found: int,
    keep: Seq<bool>,
    engine: Seq<(u64, u64)>,
    reach: Seq<u64>,
    added: Seq<(u64, u64)>,
    d: Item,
)
    requires
        0 <= found <= keep.len() <= all.len(),
        forall|k: int| 0 <= k < found && (#[trigger] all[k]).kind == ERROR ==> keep[k],
        indexes(engine, reach, all, found),
        adds(added, keep, all, found),
    ensures
        (exists|t: int| 0 <= t < kept(keep).len() && #[trigger] blocks(all, kept(keep)[t], d)) == ((
        exists|u: int| 0 <= u < engine.len() && crosses(#[trigger] engine[u], span(d))) || (exists|
            a: int,
        |
            0 <= a < added.len() && crosses(#[trigger] added[a], span(d)))),
{
    lemma_blocked_kept(all, keep, d);
    lemma_blocked_engine(all, found, engine, d);
    lemma_blocked_added(all, found, keep, added, d);
    if exists|k: int| 0 <= k < keep.len() && keep[k] && #[trigger] blocks(all, k, d) {
        let k = choose|k: int| 0 <= k < keep.len() && keep[k] && #[trigger] blocks(all, k, d);
        if k < found {
            assert(exists|k2: int| 0 <= k2 < found && #[trigger] blocks(all, k2, d));
        } else {
            assert(exists|k2: int|
                found <= k2 < keep.len() && keep[k2] && #[trigger] blocks(all, k2, d));
        }
    }
    if exists|k: int| 0 <= k < found && #[trigger] blocks(all, k, d) {
        let k = choose|k: int| 0 <= k < found && #[trigger] blocks(all, k, d);
        assert(keep[k]);
        assert(exists|k2: int| 0 <= k2 < keep.len() && keep[k2] && #[trigger] blocks(all, k2, d));
    }
    if exists|k: int| found <= k < keep.len() && keep[k] && #[trigger] blocks(all, k, d) {
        let k = choose|k: int| found <= k < keep.len() && keep[k] && #[trigger] blocks(all, k, d);
        assert(exists|k2: int| 0 <= k2 < keep.len() && keep[k2] && #[trigger] blocks(all, k2, d));
    }
}

/// `reach` holds the largest end of `spans` up to each.
pub(crate) open spec fn reaches(spans: Seq<(u64, u64)>, reach: Seq<u64>) -> bool {
    &&& reach.len() == spans.len()
    &&& forall|w: int|
        0 <= w < reach.len() ==> #[trigger] reach[w] == if w > 0 && reach[w - 1] > spans[w].1 {
            reach[w - 1]
        } else {
            spans[w].1
        }
}

/// The largest end up to `w` is at least each end up to it, and one of them.
proof fn lemma_reach(spans: Seq<(u64, u64)>, reach: Seq<u64>, w: int)
    requires
        reaches(spans, reach),
        0 <= w < spans.len(),
    ensures
        forall|u: int| 0 <= u <= w ==> (#[trigger] spans[u]).1 <= reach[w],
        exists|u: int| 0 <= u <= w && (#[trigger] spans[u]).1 == reach[w],
    decreases w,
{
    if w > 0 {
        lemma_reach(spans, reach, w - 1);
        if reach[w - 1] > spans[w].1 {
            let u = choose|u: int| 0 <= u <= w - 1 && (#[trigger] spans[u]).1 == reach[w - 1];
            assert(spans[u].1 == reach[w]);
        } else {
            assert(spans[w].1 == reach[w]);
        }
    } else {
        assert(spans[0].1 == reach[0]);
    }
}

/// The engine's errors' ranges, ordered, and the largest end up to each.
type EngineIndex = (Vec<(u64, u64)>, Vec<u64>);

/// The position below which `give_way` has looked at the hints: the `r`th hint's, or `j`.
pub(crate) open spec fn limit(hints: Seq<usize>, r: int, j: int) -> int {
    if r < hints.len() {
        hints[r] as int
    } else {
        j
    }
}

/// Inserting a range that overlaps none of `spans`, in its place, keeps them rising.
proof fn lemma_rising_insert(spans: Seq<(u64, u64)>, q: int, x: (u64, u64))
    requires
        rising(spans),
        0 <= q <= spans.len(),
        x.0 <= x.1,
        forall|t: int| 0 <= t < q ==> before(#[trigger] spans[t], x),
        forall|t: int| q <= t < spans.len() ==> !before(#[trigger] spans[t], x),
        forall|a: int| 0 <= a < spans.len() ==> !crosses(#[trigger] spans[a], x),
    ensures
        rising(spans.insert(q, x)),
{
    spans.insert_ensures(q, x);
    let new = spans.insert(q, x);
    assert forall|t: int| 0 <= t < new.len() implies (#[trigger] new[t]).0 <= new[t].1 by {
        if t > q {
            assert(new[t] == spans[t - 1]);
        }
    }
    assert forall|t: int, u: int| 0 <= t < u < new.len() implies {
        &&& before(#[trigger] new[t], #[trigger] new[u])
        &&& !crosses(new[t], new[u])
        &&& new[t].1 <= new[u].1
    } by {
        if u < q {
            assert(new[t] == spans[t] && new[u] == spans[u]);
        } else if t > q {
            assert(new[t] == spans[t - 1] && new[u] == spans[u - 1]);
        } else if t == q {
            let o = spans[u - 1];
            assert(new[u] == o);
            assert(!before(o, x));
            assert(!crosses(o, x));
            assert(o.0 <= o.1);
        } else if u == q {
            let o = spans[t];
            assert(new[t] == o);
            assert(before(o, x));
            assert(!crosses(o, x));
            assert(o.0 <= o.1);
        } else {
            assert(new[t] == spans[t] && new[u] == spans[u - 1]);
        }
    }
}

/// What a sequence with `x` inserted at `q` holds: `x`, and every element it held.
proof fn lemma_insert_members(spans: Seq<(u64, u64)>, q: int, x: (u64, u64))
    requires
        0 <= q <= spans.len(),
    ensures
        exists|b: int| 0 <= b < spans.insert(q, x).len() && #[trigger] spans.insert(q, x)[b] == x,
        forall|a: int|
            0 <= a < spans.len() ==> exists|b: int|
                0 <= b < spans.insert(q, x).len() && #[trigger] spans.insert(q, x)[b]
                    == #[trigger] spans[a],
        forall|b: int|
            0 <= b < spans.insert(q, x).len() ==> #[trigger] spans.insert(q, x)[b] == x || exists|
                a: int,
            |
                0 <= a < spans.len() && spans.insert(q, x)[b] == #[trigger] spans[a],
{
    spans.insert_ensures(q, x);
    let new = spans.insert(q, x);
    assert(new[q] == x);
    assert forall|a: int| 0 <= a < spans.len() implies exists|b: int|
        0 <= b < new.len() && #[trigger] new[b] == #[trigger] spans[a] by {
        if a < q {
            assert(new[a] == spans[a]);
        } else {
            assert(new[a + 1] == spans[a]);
        }
    }
    assert forall|b: int| 0 <= b < new.len() implies #[trigger] new[b] == x || exists|a: int|
        0 <= a < spans.len() && new[b] == #[trigger] spans[a] by {
        if b < q {
            assert(new[b] == spans[b]);
        } else if b > q {
            assert(new[b] == spans[b - 1]);
        }
    }
}

/// A span crosses one of two lists put together exactly when it crosses one of either.
proof fn lemma_concat_cross(a: Seq<(u64, u64)>, b: Seq<(u64, u64)>, x: (u64, u64))
    ensures
        (exists|t: int| 0 <= t < (a + b).len() && crosses(#[trigger] (a + b)[t], x)) == ((exists|
            t: int,
        |
            0 <= t < a.len() && crosses(#[trigger] a[t], x)) || (exists|t: int|
            0 <= t < b.len() && crosses(#[trigger] b[t], x))),
{
    let c = a + b;
    if exists|t: int| 0 <= t < c.len() && crosses(#[trigger] c[t], x) {
        let t = choose|t: int| 0 <= t < c.len() && crosses(#[trigger] c[t], x);
        if t < a.len() {
            assert(c[t] == a[t]);
        } else {
            assert(c[t] == b[t - a.len()]);
        }
    }
    if exists|t: int| 0 <= t < a.len() && crosses(#[trigger] a[t], x) {
        let t = choose|t: int| 0 <= t < a.len() && crosses(#[trigger] a[t], x);
        assert(c[t] == a[t]);
    }
    if exists|t: int| 0 <= t < b.len() && crosses(#[trigger] b[t], x) {
        let t = choose|t: int| 0 <= t < b.len() && crosses(#[trigger] b[t], x);
        assert(c[a.len() + t] == b[t]);
    }
}

/// `more` holds `x` and what `spans` holds, and nothing else.
pub(crate) open spec fn grows(
    spans: Seq<(u64, u64)>,
    more: Seq<(u64, u64)>,
    x: (u64, u64),
) -> bool {
    &&& exists|b: int| 0 <= b < more.len() && #[trigger] more[b] == x
    &&& forall|a: int|
        0 <= a < spans.len() ==> exists|b: int|
            0 <= b < more.len() && #[trigger] more[b] == #[trigger] spans[a]
    &&& forall|b: int|
        0 <= b < more.len() ==> #[trigger] more[b] == x || exists|a: int|
            0 <= a < spans.len() && more[b] == #[trigger] spans[a]
}

/// The ordered errors grown by `x`, beside the same inverted ones, grow the two together by `x`.
proof fn lemma_concat_grow(
    a: Seq<(u64, u64)>,
    more: Seq<(u64, u64)>,
    inv: Seq<(u64, u64)>,
    x: (u64, u64),
)
    requires
        grows(a, more, x),
    ensures
        grows(a + inv, more + inv, x),
{
    let (c, d) = (a + inv, more + inv);
    let b = choose|b: int| 0 <= b < more.len() && #[trigger] more[b] == x;
    assert(d[b] == x);
    assert forall|t: int| 0 <= t < c.len() implies exists|u: int|
        0 <= u < d.len() && #[trigger] d[u] == #[trigger] c[t] by {
        if t < a.len() {
            assert(c[t] == a[t]);
            let u = choose|u: int| 0 <= u < more.len() && #[trigger] more[u] == #[trigger] a[t];
            assert(d[u] == more[u]);
        } else {
            assert(c[t] == inv[t - a.len()]);
            assert(d[more.len() + t - a.len()] == inv[t - a.len()]);
        }
    }
    assert forall|u: int| 0 <= u < d.len() implies #[trigger] d[u] == x || exists|t: int|
        0 <= t < c.len() && d[u] == #[trigger] c[t] by {
        if u < more.len() {
            assert(d[u] == more[u]);
            if more[u] != x {
                let t = choose|t: int| 0 <= t < a.len() && more[u] == #[trigger] a[t];
                assert(c[t] == a[t]);
            }
        } else {
            assert(d[u] == inv[u - more.len()]);
            assert(c[a.len() + u - more.len()] == inv[u - more.len()]);
        }
    }
}

/// An inverted error pushed grows the two lists together by it.
proof fn lemma_push_grow(a: Seq<(u64, u64)>, inv: Seq<(u64, u64)>, x: (u64, u64))
    ensures
        grows(a + inv, a + inv.push(x), x),
{
    let (c, d) = (a + inv, a + inv.push(x));
    assert(d =~= c.push(x));
    assert(d[c.len() as int] == x);
    assert forall|t: int| 0 <= t < c.len() implies exists|u: int|
        0 <= u < d.len() && #[trigger] d[u] == #[trigger] c[t] by {
        assert(d[t] == c[t]);
    }
    assert forall|u: int| 0 <= u < d.len() implies #[trigger] d[u] == x || exists|t: int|
        0 <= t < c.len() && d[u] == #[trigger] c[t] by {
        if u < c.len() {
            assert(d[u] == c[u]);
        }
    }
}

/// A flag pushed for a diagnostic that is not an error kept leaves the ranges added as they are.
proof fn lemma_adds_keep(
    added: Seq<(u64, u64)>,
    keep: Seq<bool>,
    all: Seq<Item>,
    found: int,
    b: bool,
)
    requires
        adds(added, keep, all, found),
        0 <= found <= keep.len() < all.len(),
        !(b && all[keep.len() as int].kind == ERROR),
    ensures
        adds(added, keep.push(b), all, found),
{
    let next = keep.push(b);
    assert forall|k: int|
        found <= k < next.len() && next[k] && (#[trigger] all[k]).kind == ERROR implies exists|
        a: int,
    |
        0 <= a < added.len() && #[trigger] added[a] == span(all[k]) by {
        assert(keep[k]);
    }
    assert forall|a: int| 0 <= a < added.len() implies #[trigger] ecs_error(
        added,
        next,
        all,
        found,
        a,
    ) by {
        assert(ecs_error(added, keep, all, found, a));
        let k = choose|k: int|
            found <= k < keep.len() && keep[k] && all[k].kind == ERROR && #[trigger] all[k].start
                == added[a].0 && all[k].end == added[a].1;
        assert(next[k]);
    }
}

/// An ECS error kept adds its range.
proof fn lemma_adds_error(
    added: Seq<(u64, u64)>,
    more: Seq<(u64, u64)>,
    keep: Seq<bool>,
    all: Seq<Item>,
    found: int,
)
    requires
        adds(added, keep, all, found),
        0 <= found <= keep.len() < all.len(),
        all[keep.len() as int].kind == ERROR,
        grows(added, more, span(all[keep.len() as int])),
    ensures
        adds(more, keep.push(true), all, found),
{
    let next = keep.push(true);
    let j = keep.len() as int;
    assert forall|k: int|
        found <= k < next.len() && next[k] && (#[trigger] all[k]).kind == ERROR implies exists|
        a: int,
    |
        0 <= a < more.len() && #[trigger] more[a] == span(all[k]) by {
        if k < j {
            assert(keep[k]);
            let a = choose|a: int| 0 <= a < added.len() && #[trigger] added[a] == span(all[k]);
            assert(exists|b: int| 0 <= b < more.len() && #[trigger] more[b] == added[a]);
        }
    }
    assert forall|b: int| 0 <= b < more.len() implies #[trigger] ecs_error(
        more,
        next,
        all,
        found,
        b,
    ) by {
        if more[b] == span(all[j]) {
            assert(next[j] && all[j].kind == ERROR);
            assert(all[j].start == more[b].0);
        } else {
            let a = choose|a: int| 0 <= a < added.len() && more[b] == #[trigger] added[a];
            assert(ecs_error(added, keep, all, found, a));
            let k = choose|k: int|
                found <= k < keep.len() && keep[k] && all[k].kind == ERROR
                    && #[trigger] all[k].start == added[a].0 && all[k].end == added[a].1;
            assert(next[k]);
        }
    }
}

/// A flag pushed for a diagnostic that is not a hint kept leaves the hints as they are.
proof fn lemma_hints_keep(hints: Seq<usize>, keep: Seq<bool>, all: Seq<Item>, b: bool)
    requires
        hints_kept(hints, keep, all),
        keep.len() < all.len(),
        !(b && all[keep.len() as int].kind == HINT),
    ensures
        hints_kept(hints, keep.push(b), all),
{
    let next = keep.push(b);
    assert forall|a: int| 0 <= a < hints.len() implies hints[a] < next.len()
        && next[#[trigger] hints[a] as int] && all[hints[a] as int].kind == HINT by {
        assert(keep[hints[a] as int]);
    }
    assert forall|k: int|
        0 <= k < next.len() && next[k] && (#[trigger] all[k]).kind == HINT implies exists|a: int|
        0 <= a < hints.len() && #[trigger] hints[a] == k by {
        assert(keep[k]);
    }
}

/// A hint kept joins the hints, last.
proof fn lemma_hints_hint(hints: Seq<usize>, keep: Seq<bool>, all: Seq<Item>)
    requires
        hints_kept(hints, keep, all),
        keep.len() < all.len(),
        keep.len() <= usize::MAX,
        all[keep.len() as int].kind == HINT,
    ensures
        hints_kept(hints.push(keep.len() as usize), keep.push(true), all),
{
    let next = keep.push(true);
    let more = hints.push(keep.len() as usize);
    assert forall|a: int| 0 <= a < more.len() implies more[a] < next.len()
        && next[#[trigger] more[a] as int] && all[more[a] as int].kind == HINT by {
        if a < hints.len() {
            assert(more[a] == hints[a]);
            assert(keep[hints[a] as int]);
        }
    }
    assert forall|a: int, c: int| 0 <= a < c < more.len() implies #[trigger] more[a]
        < #[trigger] more[c] by {
        if c < hints.len() {
            assert(hints[a] < hints[c]);
        } else {
            assert(more[a] == hints[a]);
            assert(keep[hints[a] as int]);
        }
    }
    assert forall|k: int|
        0 <= k < next.len() && next[k] && (#[trigger] all[k]).kind == HINT implies exists|a: int|
        0 <= a < more.len() && #[trigger] more[a] == k by {
        if k == keep.len() {
            assert(more[hints.len() as int] == k);
        } else {
            assert(keep[k]);
            let a = choose|a: int| 0 <= a < hints.len() && #[trigger] hints[a] == k;
            assert(more[a] == k);
        }
    }
}

/// A flag pushed counts once for its identity when set.
proof fn lemma_counts_push(counts: Seq<usize>, keep: Seq<bool>, all: Seq<Item>, b: bool)
    requires
        counts_kept(counts, keep, all),
        keep.len() < all.len() <= usize::MAX,
        all[keep.len() as int].id < all.len(),
        b ==> counts[all[keep.len() as int].id as int] == 0,
    ensures
        counts_kept(
            if b {
                counts.update(all[keep.len() as int].id as int, 1)
            } else {
                counts
            },
            keep.push(b),
            all,
        ),
{
    let x = all[keep.len() as int].id;
    let next = if b {
        counts.update(x as int, 1)
    } else {
        counts
    };
    assert forall|y: int| 0 <= y < next.len() implies #[trigger] next[y] == count(
        keep.push(b),
        all,
        y as usize,
    ) by {
        lemma_count_push(keep, all, b, y as usize);
        assert(counts[y] == count(keep, all, y as usize));
        if y == x as int {
            assert(y as usize == x);
        } else {
            assert(y as usize != x);
        }
    }
}

/// What a `Table` holds.
pub(crate) uninterp spec fn table_view<K>(t: &Table<K>) -> Map<K, usize>;

impl<K> View for Table<K> {
    type V = Map<K, usize>;

    closed spec fn view(&self) -> Map<K, usize> {
        table_view(self)
    }
}

/// What makes two diagnostics the same: their range (by `key`), code and message.
pub(crate) open spec fn ident<K>(e: (u8, u64, u64, K)) -> (u64, u64, K) {
    (e.1, e.2, e.3)
}

/// `ids` number the identities of `entries`: equal numbers exactly for equal identities, each
/// below their count.
pub(crate) open spec fn numbers<K>(entries: Seq<(u8, u64, u64, K)>, ids: Seq<usize>) -> bool {
    &&& ids.len() == entries.len()
    &&& forall|i: int| 0 <= i < ids.len() ==> #[trigger] ids[i] < ids.len()
    &&& forall|i: int, j: int|
        #![trigger ids[i], ids[j]]
        0 <= i < ids.len() && 0 <= j < ids.len() ==> ((ids[i] == ids[j]) == (ident(entries[i])
            == ident(entries[j])))
}

/// The items `merge_kept` reads of `entries`, numbered by `ids`.
pub(crate) open spec fn items_of<K>(entries: Seq<(u8, u64, u64, K)>, ids: Seq<usize>) -> Seq<Item> {
    Seq::new(
        entries.len(),
        |i: int| Item { kind: entries[i].0, id: ids[i], start: entries[i].1, end: entries[i].2 },
    )
}

} // verus!

/// Add the ECS diagnostics to an engine's own. An ECS error where the engine
/// already reports an error says the same thing and is dropped; the
/// engine's hints at an ECS error (a type the engine could only suspect)
/// give way to it.
///
/// Each ECS diagnostic is checked against indexes, not against every finding:
/// a query with thousands of findings (one per element of a long `in` list)
/// took a minute when each was compared with all the others. The result is
/// the one the pairwise comparison gives, in the same order, for every input
/// (inverted ranges included): proved, with the errors added kept disjoint
/// (`merge_entries`, `cargo xtask verify`).
pub fn merge(found: &mut Vec<Diagnostic>, ecs: Vec<Diagnostic>) {
    MERGE_STEPS.set(MERGE_STEPS.get() + found.len() + ecs.len());
    if ecs.is_empty() {
        return;
    }
    let at = |p: opentide_core::Position| key(p.line, p.character);
    let (keep, steps) = {
        // What the merge reads of each diagnostic: its kind, its range and, with the range,
        // its identity's code and message.
        let entries: Vec<(u8, u64, u64, (&str, &str))> = found
            .iter()
            .chain(&ecs)
            .map(|d| {
                let kind = match d.severity {
                    Severity::Error => ERROR,
                    Severity::Hint => HINT,
                    Severity::Warning | Severity::Information => OTHER,
                };
                (
                    kind,
                    at(d.range.start),
                    at(d.range.end),
                    (d.code.as_str(), d.message.as_str()),
                )
            })
            .collect();
        merge_entries(&entries, found.len())
    };
    MERGE_STEPS.set(MERGE_STEPS.get() + steps);
    let (engine, added) = keep.split_at(found.len());
    let mut flags = engine.iter();
    found.retain(|_| flags.next().copied().unwrap_or(true));
    found.extend(
        ecs.into_iter()
            .zip(added)
            .filter_map(|(d, &kept)| kept.then_some(d)),
    );
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Diagnostics on two lines of six columns, from `seed`: overlapping, touching, empty and
    /// equal ranges, each severity, repeated codes and messages.
    fn diagnostics(seed: &mut u64, n: usize) -> Vec<Diagnostic> {
        let mut next = |m: u64| {
            *seed = seed
                .wrapping_mul(6_364_136_223_846_793_005)
                .wrapping_add(1_442_695_040_888_963_407);
            u32::try_from((*seed >> 33) % m).unwrap_or(0)
        };
        (0..n)
            .map(|_| {
                let start = opentide_core::Position::new(next(2), next(6));
                let mut end = opentide_core::Position::new(next(2), next(6));
                if (end.line, end.character) < (start.line, start.character) {
                    end = start;
                }
                let range = Range::new(start, end);
                let code = ["a", "b"][next(2) as usize];
                let message = format!("m{}", next(2));
                match next(3) {
                    0 => Diagnostic::error(code, message, range),
                    1 => Diagnostic::warning(code, message, range),
                    _ => Diagnostic {
                        severity: Severity::Hint,
                        ..Diagnostic::warning(code, message, range)
                    },
                }
            })
            .collect()
    }

    #[test]
    fn merge_is_the_pairwise_merge() {
        let mut seed = 7;
        for round in 0..5_000 {
            let found = diagnostics(&mut seed, round % 7);
            let ecs = diagnostics(&mut seed, round % 5 + 1);
            let (mut fast, mut slow) = (found.clone(), found);
            merge(&mut fast, ecs.clone());
            merge_pairwise(&mut slow, ecs);
            assert_eq!(fast, slow, "round {round}");
        }
    }

    #[test]
    fn merge_reads_inverted_ranges_pairwise() {
        // `(5, 0)` overlaps no error added before it, and the next error overlaps `(1, 10)`,
        // which the probe of the added errors missed: it looked at `(5, 0)`, the last to start.
        let at = |start: u32, end: u32| {
            Range::new(
                opentide_core::Position::new(0, start),
                opentide_core::Position::new(0, end),
            )
        };
        let ecs = vec![
            Diagnostic::error(codes::ECS_TYPE_MISMATCH, "a", at(1, 10)),
            Diagnostic::error(codes::ECS_TYPE_MISMATCH, "b", at(5, 0)),
            Diagnostic::error(codes::ECS_TYPE_MISMATCH, "c", at(6, 8)),
        ];
        let mut found = Vec::new();
        merge(&mut found, ecs.clone());
        assert_eq!(found, ecs[..2]);
        // And at random, with inverted ranges among the rest.
        let mut seed = 11;
        for round in 0..5_000 {
            let mut found = diagnostics(&mut seed, round % 7);
            let mut ecs = diagnostics(&mut seed, round % 5 + 1);
            for d in found.iter_mut().chain(&mut ecs).step_by(3) {
                d.range = Range::new(d.range.end, d.range.start);
            }
            let (mut fast, mut slow) = (found.clone(), found);
            merge(&mut fast, ecs.clone());
            merge_pairwise(&mut slow, ecs);
            assert_eq!(fast, slow, "round {round}");
        }
    }

    #[test]
    fn merge_is_linear() {
        // One field comparison and one unknown-field warning per element of a long list, and
        // as many ECS type errors: each was compared with every finding.
        let at = |i: u32| {
            Range::new(
                opentide_core::Position::new(0, i * 4),
                opentide_core::Position::new(0, i * 4 + 3),
            )
        };
        let steps = |n: u32| {
            let mut found: Vec<Diagnostic> = (0..n)
                .map(|i| Diagnostic::warning("field_comparison", "f", at(i)))
                .collect();
            let ecs: Vec<Diagnostic> = (0..n)
                .flat_map(|i| {
                    [
                        Diagnostic::warning(codes::ECS_UNKNOWN_FIELD, "u", at(i)),
                        Diagnostic::error(codes::ECS_TYPE_MISMATCH, "t", at(i)),
                    ]
                })
                .collect();
            let before = merge_steps();
            merge(&mut found, ecs);
            assert_eq!(found.len(), 3 * n as usize);
            merge_steps() - before
        };
        let (small, large) = (steps(1_000), steps(4_000));
        assert!(
            large < small * 8,
            "{small} steps for 1,000, {large} for 4,000"
        );
        // The ECS errors in reverse order of position: each is added before all the others,
        // which an insertion that shifts the errors added made quadratic.
        let reversed = |n: u32| {
            let ecs: Vec<Diagnostic> = (0..n)
                .rev()
                .map(|i| Diagnostic::error(codes::ECS_TYPE_MISMATCH, "t", at(i)))
                .collect();
            let mut found = Vec::new();
            let before = merge_steps();
            merge(&mut found, ecs);
            assert_eq!(found.len(), n as usize);
            merge_steps() - before
        };
        let (small, large) = (reversed(1_000), reversed(4_000));
        assert!(
            large < small * 8,
            "{small} steps for 1,000 in reverse, {large} for 4,000"
        );
    }

    #[test]
    fn merge_counts_the_lookups_it_makes_besides_the_diagnostics_it_reads() {
        // `merge` adds the diagnostics it reads (the findings and the ECS ones) and then the
        // index lookups it made for them: the count only goes up, by more than the diagnostics.
        let range = |i: u32| {
            Range::new(
                opentide_core::Position::new(0, i * 4),
                opentide_core::Position::new(0, i * 4 + 3),
            )
        };
        // The engine's hint at a range, then an ECS error at the same one: the merge reads the hint.
        let mut hint = Diagnostic::warning("field_comparison", "f", range(0));
        hint.severity = Severity::Hint;
        let mut found = vec![hint];
        let ecs = vec![Diagnostic::error(codes::ECS_TYPE_MISMATCH, "t", range(0))];
        let read = found.len() + ecs.len();
        let before = merge_steps();
        merge(&mut found, ecs);
        assert_eq!(found.len(), 1, "the error replaced the hint");
        let counted = merge_steps() - before;
        assert!(
            counted > read,
            "{counted} steps counted for {read} diagnostics: the lookups were not added"
        );
    }

    #[test]
    fn declared_fields_are_mapped_with_their_type() {
        // The only test in this crate that installs datasets.
        datasets::install(Some(
            datasets::DeclaredDatasets::from_visibility(
                r#"
[[logsources]]
name = "logs-custom.app-*"
description = "Custom app."
system = "elastic"

[logsources.columns]
"process.custom_flag" = { type = "boolean" }
"process.pid" = { type = "keyword" }
"process.nmae" = { type = "keyword" }
"#,
            )
            .unwrap(),
        ));
        assert_eq!(
            unknown_field("process.nmae").as_deref(),
            Some("process.name")
        );
        assert_eq!(field_type("process.pid").unwrap().0, ValueType::Numeric);
        for indices in [
            &["logs-custom.app-default"][..],
            &["logs-custom.*"],
            &["remote:logs-custom.app-x::data"],
        ] {
            with_declared_fields(indices, || {
                assert_eq!(unknown_field("process.nmae"), None);
                assert_eq!(unknown_field("process.nmae.keyword"), None);
                assert_eq!(
                    field_type("process.custom_flag"),
                    Some((ValueType::Boolean, "boolean"))
                );
                // The declared type replaces ECS's.
                assert_eq!(
                    field_type("process.pid"),
                    Some((ValueType::String, "keyword"))
                );
                let d = type_mismatch("process.pid", "keyword", "x", Range::point(0, 0));
                assert!(d.message.contains("in visibility.toml"), "{}", d.message);
            });
        }
        // Another index's fields are not declared, and the scope ends.
        with_declared_fields(&["logs-other-*"], || {
            assert_eq!(
                unknown_field("process.nmae").as_deref(),
                Some("process.name")
            );
        });
        assert_eq!(field_type("process.pid").unwrap().0, ValueType::Numeric);
        datasets::install(None);
    }

    #[test]
    fn types_and_multi_fields() {
        assert_eq!(
            field_type("source.ip"),
            Some((ValueType::Ip, "ip")),
            "ip field"
        );
        assert_eq!(field_type("process.pid").unwrap().0, ValueType::Numeric);
        assert_eq!(field_type("@timestamp").unwrap().0, ValueType::Date);
        assert_eq!(
            field_type("process.command_line.text").unwrap().0,
            ValueType::String
        );
        assert_eq!(
            field_type("process.name.caseless").unwrap().0,
            ValueType::String
        );
        assert_eq!(
            field_type("process.executable.keyword").unwrap().0,
            ValueType::String
        );
        // A multi-field of a non-string field is not typed.
        assert_eq!(field_type("process.pid.keyword"), None);
        assert_eq!(field_type("azure.signinlogs.properties.x"), None);
        assert!(is_object("host") && is_object("process.parent") && is_object("labels"));
        assert!(!is_object("host.name") && !is_object("custom"));
    }

    #[test]
    fn unknown_fields_are_near_misses_under_field_sets() {
        let suggest = |name: &str| unknown_field(name);
        assert_eq!(suggest("process.nmae").as_deref(), Some("process.name"));
        assert_eq!(suggest("process.Name").as_deref(), Some("process.name"));
        assert_eq!(
            suggest("process.parent.executabel").as_deref(),
            Some("process.parent.executable")
        );
        assert_eq!(
            suggest("process.nmae.caseless").as_deref(),
            Some("process.name.caseless")
        );
        // In ECS, a known multi-field, or a multi-field of a known field.
        for name in [
            "process.name",
            "process.command_line.text",
            "process.name.caseless",
            "file.path.keyword",
        ] {
            assert_eq!(unknown_field(name), None, "{name}");
        }
        // Custom fields ECS allows, integration namespaces, wildcards,
        // Elastic Defend's `Ext`, and names far from any ECS field.
        for name in [
            "labels.team",
            "container.labels.app",
            "azure.signinlogs.properties.app",
            "okta.event_type",
            "winlog.event_id",
            "process.Ext.api.name",
            "file.Ext.header_bytes",
            "process.*",
            "process.my_custom_field",
            "message",
            "nmae",
        ] {
            assert_eq!(unknown_field(name), None, "{name}");
        }
        let d = unknown_field_diagnostic("process.nmae", || Range::point(0, 0)).unwrap();
        assert_eq!(d.code, codes::ECS_UNKNOWN_FIELD);
        assert_eq!(d.severity, Severity::Warning);
        assert_eq!(d.suggestion.as_deref(), Some("process.name"));
    }

    #[test]
    fn values_that_cannot_be_terms() {
        use ValueType::*;
        assert!(value_problem(Numeric, "abc").is_some());
        assert!(value_problem(Numeric, "4624").is_none());
        assert!(value_problem(Numeric, "-1.5e3").is_none());
        assert!(value_problem(Ip, "abc").is_some());
        assert!(value_problem(Ip, "10").is_some());
        assert!(value_problem(Ip, "10.0.0.0/8").is_none());
        assert!(value_problem(Ip, "::1").is_none());
        assert!(value_problem(Ip, "fe80::/10").is_none());
        // Shaped like an address: left to Elasticsearch.
        assert!(value_problem(Ip, "010.0.0.1").is_none());
        assert!(value_problem(Date, "abc").is_some());
        assert!(value_problem(Date, "now/d").is_none());
        assert!(value_problem(Date, "2024-01-01").is_none());
        assert!(value_problem(Boolean, "abc").is_some());
        assert!(value_problem(Boolean, "true").is_none());
        assert!(value_problem(String, "anything").is_none());
    }

    #[test]
    fn ecs_indices() {
        assert!(indices_are_ecs(&["logs-*"]));
        assert!(indices_are_ecs(&[
            "logs-endpoint.events.*",
            "logs-windows.*"
        ]));
        assert!(indices_are_ecs(&["logs-*,-logs-test*"]));
        assert!(indices_are_ecs(&["remote:logs-*"]));
        assert!(!indices_are_ecs(&["logs-*", "winlogbeat-*"]));
        assert!(!indices_are_ecs(&["logs*"]));
        assert!(!indices_are_ecs(&["logs-*::failures"]));
        assert!(!indices_are_ecs::<&str>(&[]));
        assert!(!indices_are_ecs(&["-logs-*"]));
    }

    #[test]
    fn merge_drops_duplicates_and_hints() {
        let r = Range::point(0, 1);
        let mut hint = Diagnostic::warning("eql_argument_type", "maybe", r);
        hint.severity = Severity::Hint;
        let mut found = vec![hint];
        merge(&mut found, vec![type_mismatch("x", "long", "LIKE", r)]);
        assert_eq!(found.len(), 1);
        assert_eq!(found[0].code, codes::ECS_TYPE_MISMATCH);
        let mut found = vec![Diagnostic::error("eql_argument_type", "no", r)];
        merge(&mut found, vec![type_mismatch("x", "long", "LIKE", r)]);
        assert_eq!(found.len(), 1);
        assert_eq!(found[0].code, "eql_argument_type");
    }
}
