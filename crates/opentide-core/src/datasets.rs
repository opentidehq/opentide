//! Datasets a workspace declares in `visibility.toml`, per platform, and the
//! columns a log source lists for its dataset (`visibility::1.0`, #146).
//!
//! A log source's `name` is its dataset: a KQL table (or workspace function)
//! for `sentinel` and `microsoft_defender`, a sourcetype for `splunk`, an
//! index pattern or data stream for `elastic`. The engine reads them from the
//! `visibility.toml` text itself ([`DeclaredDatasets::from_visibility`]); a
//! host installs them for the process ([`install`]), again whenever the file
//! changes. The query engines ask [`current`] whether a name a query reads is
//! declared. Checking is opt-in per platform: a workspace with no Splunk log
//! source never gets a warning about a sourcetype.
//!
//! Declarations are per `system`, so a Splunk sourcetype never makes a
//! Sentinel table known.
//!
//! A few systems declare *fields only* ([`Declares::Fields`]): `graylog`
//! log sources list `columns` (the fields a site's messages hold), but a
//! Graylog Lucene query names no dataset, so nothing is checked against the
//! log source's `name`. Those log sources have no [`DatasetKind`] and are not
//! in [`DeclaredDatasets::names`], [`DeclaredDatasets::sources`] or
//! [`DeclaredDatasets::status`]; their columns are read through
//! [`DeclaredDatasets::declared_fields`] and
//! [`DeclaredDatasets::declares_field`].

use crate::platform::PlatformId;
use serde::{Deserialize, Serialize};
use std::cell::RefCell;
use std::collections::BTreeMap;
use std::marker::PhantomData;
use std::sync::{Arc, OnceLock, RwLock};
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;

/// The kind of dataset a log source's `name` is, by its `system`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum DatasetKind {
    /// KQL tables and functions (`sentinel`, `microsoft_defender`).
    Tables,
    /// Splunk `sourcetype=`.
    Sourcetypes,
    /// Elastic index patterns and data streams (`index`, ES|QL `FROM`).
    Indices,
}

impl DatasetKind {
    /// The kind a log source of `system` declares; `None` for a system
    /// whose log sources declare nothing to the query checks.
    pub fn of_system(system: &str) -> Option<Self> {
        match Declares::of(PlatformId::parse(system)?) {
            Declares::Datasets(kind) => Some(kind),
            Declares::Fields | Declares::Nothing => None,
        }
    }

    /// What a name of this kind is called in a message (`table`,
    /// `sourcetype`, `index pattern`).
    pub fn label(self) -> &'static str {
        match self {
            Self::Tables => "table",
            Self::Sourcetypes => "sourcetype",
            Self::Indices => "index pattern",
        }
    }

    /// Splunk names match without regard to case; KQL tables and Elastic
    /// indices do not.
    fn case_insensitive(self) -> bool {
        self == Self::Sourcetypes
    }

    /// Whether `declared`, a name or pattern a log source declares, covers
    /// `used`, a name (or pattern) a query reads: `*` in either matches any
    /// run of characters, Splunk names ignore case ([`DeclaredDatasets::status`]).
    pub fn covers(self, declared: &str, used: &str) -> bool {
        let (declared, used) = if self.case_insensitive() {
            (
                declared.to_ascii_lowercase(),
                used.trim().to_ascii_lowercase(),
            )
        } else {
            (declared.to_string(), used.trim().to_string())
        };
        glob_matches(&declared, &used) || (used.contains('*') && glob_matches(&used, &declared))
    }
}

/// What a platform's log sources declare to the query checks.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Declares {
    /// Datasets, by `name`, and their fields.
    Datasets(DatasetKind),
    /// Fields only (`columns`): no dataset name is checked, so the platform
    /// has no [`DatasetKind`] ([`DeclaredDatasets::declared_fields`]).
    Fields,
    /// Nothing.
    Nothing,
}

impl Declares {
    /// What the log sources of `platform` declare.
    #[must_use]
    pub const fn of(platform: PlatformId) -> Self {
        match platform {
            PlatformId::Sentinel | PlatformId::MicrosoftDefender => {
                Self::Datasets(DatasetKind::Tables)
            }
            PlatformId::Splunk => Self::Datasets(DatasetKind::Sourcetypes),
            PlatformId::Elastic => Self::Datasets(DatasetKind::Indices),
            PlatformId::Graylog => Self::Fields,
            PlatformId::SentinelOne
            | PlatformId::Crowdstrike
            | PlatformId::Harfanglab
            | PlatformId::CarbonBlackCloud
            | PlatformId::Sysdig
            | PlatformId::Bitdefender
            | PlatformId::Exabeam
            | PlatformId::GoogleSecops
            | PlatformId::Datadog
            | PlatformId::Rapid7 => Self::Nothing,
        }
    }

    /// What a log source of `system` declares: nothing where the system is
    /// no platform of opentide's (`okta`).
    #[must_use]
    pub fn of_system(system: &str) -> Self {
        PlatformId::parse(system).map_or(Self::Nothing, Self::of)
    }
}

/// A dataset a query reads and the workspace does not declare: what a
/// `[[logsources]]` entry of `visibility.toml` would name.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct UndeclaredDataset {
    /// The entry's `system`.
    pub platform: PlatformId,
    /// The entry's `name`, as the query reads it.
    pub name: String,
}

/// What the workspace says about one name.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Declaration {
    /// The workspace has no log source for the platform, so the name is not
    /// checked.
    Unchecked,
    /// A declared name, or a declared pattern, covers it.
    Declared,
    /// The workspace has log sources for the platform, and none covers this
    /// name.
    Undeclared,
}

/// One column a log source lists for its dataset
/// (`[logsources.columns]`, `Name = { type = "...", description = "..." }`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DeclaredColumn {
    /// The column name as the platform spells it: the key, kept as written.
    pub name: String,
    /// The type, from the system's type set (KQL scalar types, Splunk
    /// `string`/`number`/`boolean`, Elasticsearch field types). `None` when
    /// the entry has none (opentide's validation reports it).
    pub type_name: Option<String>,
    pub description: Option<String>,
}

/// A `[[logsources]]` entry of a system that declares datasets.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DeclaredSource {
    /// The `system` (`sentinel`, `splunk`, ...).
    pub system: String,
    /// The `name`: the dataset (a table, sourcetype or index pattern).
    pub name: String,
    pub description: Option<String>,
    /// The dataset's columns, in key order.
    pub columns: Vec<DeclaredColumn>,
}

impl DeclaredSource {
    /// The kind of dataset `name` is.
    #[expect(
        clippy::expect_used,
        reason = "from_visibility and from_names keep only systems with a dataset kind; a source built by hand with another system is a caller's bug"
    )]
    pub fn kind(&self) -> DatasetKind {
        DatasetKind::of_system(&self.system).expect("only systems with a dataset kind are kept")
    }
}

/// Why a `visibility.toml` cannot be read ([`DeclaredDatasets::from_visibility`]).
#[derive(Debug, Clone, PartialEq, thiserror::Error)]
#[non_exhaustive]
pub enum VisibilityError {
    /// The text is not TOML; the parser's own words.
    #[error("{0}")]
    NotToml(#[from] toml::de::Error),
}

/// The declared datasets: the log sources, by platform, in file order.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct DeclaredDatasets {
    platforms: BTreeMap<String, Vec<String>>,
    sources: Vec<DeclaredSource>,
    /// The log sources of fields-only systems ([`Declares::Fields`]), in file order: kept apart so
    /// that no dataset name of theirs is ever checked.
    field_sources: Vec<DeclaredSource>,
}

/// A trimmed, non-empty string value of `key`.
fn string(table: &toml::Table, key: &str) -> Option<String> {
    let value = table.get(key)?.as_str()?.trim();
    (!value.is_empty()).then(|| value.to_string())
}

impl DeclaredDatasets {
    /// The datasets the `[[logsources]]` of a `visibility.toml` declare,
    /// with the columns each lists:
    ///
    /// ```toml
    /// [[logsources]]
    /// name = "Contoso_Audit_CL"
    /// description = "Administrative audit events"
    /// system = "sentinel"
    ///
    /// [logsources.columns]
    /// Actor_s = { type = "string", description = "UPN of the account that made the change" }
    /// ```
    ///
    /// A leading byte-order mark is skipped. Text that is not TOML is an
    /// error; a log source without a `name`, of a system that declares no
    /// dataset, or a column that is not a table, is left out (opentide's
    /// validation reports it), and so are the keys of opentide 0.20.0
    /// (`tables = [...]`, `indexes`, `sourcetypes`, `macros`, `indices`,
    /// `data_views`, `ecs`), which the format no longer has.
    pub fn from_visibility(text: &str) -> Result<Self, VisibilityError> {
        let text = text.strip_prefix('\u{feff}').unwrap_or(text);
        let file: toml::Table = toml::from_str(text)?;
        let mut out = Self::default();
        let sources = file.get("logsources").and_then(|v| v.as_array());
        for source in sources.into_iter().flatten().filter_map(|v| v.as_table()) {
            let Some(system) = source.get("system").and_then(|v| v.as_str()) else {
                continue;
            };
            let declares = Declares::of_system(system);
            if declares == Declares::Nothing {
                continue;
            }
            let Some(name) = string(source, "name") else {
                continue;
            };
            let columns = source
                .get("columns")
                .and_then(|v| v.as_table())
                .into_iter()
                .flatten()
                .filter(|(column, _)| !column.trim().is_empty())
                .filter_map(|(column, value)| {
                    let value = value.as_table()?;
                    Some(DeclaredColumn {
                        name: column.clone(),
                        type_name: string(value, "type"),
                        description: string(value, "description"),
                    })
                })
                .collect();
            let source = DeclaredSource {
                system: system.to_string(),
                name,
                description: string(source, "description"),
                columns,
            };
            match declares {
                Declares::Datasets(_) => out.push(source),
                Declares::Fields => out.field_sources.push(source),
                Declares::Nothing => {}
            }
        }
        Ok(out)
    }

    fn push(&mut self, source: DeclaredSource) {
        self.platforms
            .entry(source.system.clone())
            .or_default()
            .push(source.name.clone());
        self.sources.push(source);
    }

    /// Both declarations: every log source of `self`, then each of `other`
    /// that `self` does not hold already. A column either declares is known.
    #[must_use]
    pub fn union(&self, other: &Self) -> Self {
        let mut out = self.clone();
        for source in &other.sources {
            if !out.sources.contains(source) {
                out.push(source.clone());
            }
        }
        for source in &other.field_sources {
            if !out.field_sources.contains(source) {
                out.field_sources.push(source.clone());
            }
        }
        out
    }

    /// Declarations built in code, for tests and hosts that have them already:
    /// one log source, without columns, per `(platform, name)`.
    pub fn from_names<'a>(entries: impl IntoIterator<Item = (&'a str, &'a [&'a str])>) -> Self {
        let mut out = Self::default();
        for (platform, names) in entries {
            if DatasetKind::of_system(platform).is_none() {
                continue;
            }
            for name in names {
                out.push(DeclaredSource {
                    system: platform.to_string(),
                    name: name.to_string(),
                    description: None,
                    columns: Vec::new(),
                });
            }
        }
        out
    }

    /// Nothing declared for any platform: no dataset, and no field of a
    /// fields-only system ([`Declares::Fields`]).
    pub fn is_empty(&self) -> bool {
        self.platforms.is_empty() && self.field_sources.is_empty()
    }

    /// The columns the log sources of `system`, a fields-only system
    /// ([`Declares::Fields`], `graylog`), list: `(log source name, column)`,
    /// the log sources in file order and each one's columns in key order.
    /// Nothing for any other system, whose columns are read
    /// through [`DeclaredDatasets::sources`].
    pub fn declared_fields(&self, system: &str) -> impl Iterator<Item = (&str, &DeclaredColumn)> {
        self.field_sources
            .iter()
            .filter(move |s| s.system == system)
            .flat_map(|s| s.columns.iter().map(move |c| (s.name.as_str(), c)))
    }

    /// Whether a log source of the fields-only `system` lists a column called
    /// `name`. The match is exact and case-sensitive: Graylog (OpenSearch)
    /// field names are, so `Source_IP` does not declare `source_ip`.
    pub fn declares_field(&self, system: &str, name: &str) -> bool {
        self.declared_fields(system).any(|(_, c)| c.name == name)
    }

    /// The names (and patterns) the log sources of `platform` declare.
    pub fn names(&self, platform: &str) -> &[String] {
        self.platforms
            .get(platform)
            .map(Vec::as_slice)
            .unwrap_or(&[])
    }

    /// The log sources of `platform`, in file order.
    pub fn sources(&self, platform: &str) -> impl Iterator<Item = &DeclaredSource> {
        self.sources.iter().filter(move |s| s.system == platform)
    }

    /// The log sources of `platform` that list columns.
    pub fn sources_with_columns(&self, platform: &str) -> impl Iterator<Item = &DeclaredSource> {
        self.sources(platform).filter(|s| !s.columns.is_empty())
    }

    /// Whether the workspace has a log source for `platform`: the opt-in for
    /// warning about undeclared names.
    pub fn declares(&self, platform: &str) -> bool {
        !self.names(platform).is_empty()
    }

    /// Whether `name`, as a query reads it, is declared for `platform`.
    ///
    /// A declared name may hold `*` (`*_CL`, `logs-*`), which matches any run
    /// of characters. A name the query reads may hold `*` too (an index
    /// pattern, `sourcetype=win*`): it is declared when a declared pattern
    /// covers it (`logs-*` covers `logs-azure.*`) or when it reaches a
    /// declared name (`win*` reaches `wineventlog`).
    pub fn status(&self, platform: &str, name: &str) -> Declaration {
        let declared = self.names(platform);
        let Some(kind) = DatasetKind::of_system(platform) else {
            return Declaration::Unchecked;
        };
        if declared.is_empty() {
            return Declaration::Unchecked;
        }
        if declared.iter().any(|d| kind.covers(d, name)) {
            Declaration::Declared
        } else {
            Declaration::Undeclared
        }
    }
}

/// Where `needle` stands in `haystack`, as three questions a closed list of values is asked
/// ([`find`], so linear in both lengths): whether it is all of it, its start, or in it.
///
/// Proved: each answer is exactly the occurrence it names.
#[must_use]
#[verus_spec(r =>
    ensures
        r.0 == (haystack@ == needle@),
        r.1 == occurs_at(haystack@, needle@, 0),
        r.2 == exists|k: int| occurs_at(haystack@, needle@, k),
)]
pub fn places(haystack: &[u8], needle: &[u8]) -> (bool, bool, bool) {
    let found = find(haystack, needle);
    let start = matches!(found, Some(0));
    let whole = start && haystack.len() == needle.len();
    proof! {
        if haystack@ == needle@ {
            assert(haystack@.subrange(0, needle@.len() as int) =~= needle@);
            assert(occurs_at(haystack@, needle@, 0));
        }
        if whole {
            assert(haystack@.subrange(0, needle@.len() as int) =~= haystack@);
        }
        if occurs_at(haystack@, needle@, 0) {
            assert(found is Some);
            assert(found->0 == 0);
        }
    }
    (whole, start, found.is_some())
}

/// The leftmost occurrence of `needle` in `haystack`: memchr's substring
/// search, linear in both lengths (`memchr::memmem::find`'s documented
/// bound). Trusted, not proved: docs/internal/proofs.md.
#[verus_verify(external_body)]
#[verus_spec(r =>
    ensures
        match r {
            Some(k) => occurs_at(haystack@, needle@, k as int) && forall|j: int|
                0 <= j < k ==> !#[trigger] occurs_at(haystack@, needle@, j),
            None => forall|j: int| !#[trigger] occurs_at(haystack@, needle@, j),
        },
)]
pub(crate) fn find(haystack: &[u8], needle: &[u8]) -> Option<usize> {
    #[cfg(test)]
    SEARCHED.set(SEARCHED.get() + haystack.len() + needle.len() + 1);
    memchr::memmem::find(haystack, needle)
}

#[cfg(test)]
thread_local! {
    /// What this thread's searches were given, as the proofs charge each call
    /// to `find`: the haystack, the needle and one. The searches' share of the
    /// ghost `steps` (it leaves out `has_at`'s comparisons), for the work test.
    static SEARCHED: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

/// Whether `t` holds `s` at `at`. `steps` counts the work: one for the
/// call and one per byte compared, so at most what is left of `t` and one,
/// and at most the length of `s` and one.
#[verus_spec(r =>
    with
        Tracked(steps): Tracked<&mut Ghost<nat>>
    requires
        at <= t@.len(),
    ensures
        r == occurs_at(t@, s@, at as int),
        final(steps)@ <= old(steps)@ + (t@.len() - at) + 1,
        final(steps)@ <= old(steps)@ + s@.len() + 1,
)]
fn has_at(t: &[u8], at: usize, s: &[u8]) -> bool {
    proof! { *steps = Ghost(steps@ + 1); }
    let len = t.len();
    if s.len() > len - at {
        return false;
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            len == t@.len(),
            0 <= i <= s@.len(),
            at + s@.len() <= t@.len(),
            forall|j: int| 0 <= j < i ==> #[trigger] t@[at + j] == s@[j],
            steps@ == old(steps)@ + 1 + i,
        decreases s@.len() - i,
    ))]
    while i < s.len() {
        proof! { *steps = Ghost(steps@ + 1); }
        if t[at + i] != s[i] {
            proof! {
                assert(t@.subrange(at as int, at + s@.len())[i as int] != s@[i as int]);
            }
            return false;
        }
        i += 1;
    }
    proof! {
        assert forall|j: int| 0 <= j < s@.len() implies #[trigger] t@.subrange(
            at as int,
            at + s@.len(),
        )[j] == s@[j] by {
            assert(t@[at + j] == s@[j]);
        }
        assert(t@.subrange(at as int, at + s@.len()) =~= s@);
    }
    true
}

/// The leftmost occurrence of `needle` in `rest`, with the work of finding it
/// bounded by where it is: `find` (trusted, linear in what it is given) over
/// windows of candidate starts that double, each window's haystack cut so that
/// a match in it starts inside the window. A window `[lo, lo + w)`, with
/// `w = lo + m + 1` (`m` the needle's length), costs at most `3w`, and the
/// windows before it sum to `lo`: so the work is `6 × position + 3m + 3`, an
/// absent needle `6 × rest + 3m + 3`, and never the `rest` a plain search is
/// charged for a needle found near the start.
///
/// `steps` counts what each search is given (its haystack and needle) and one.
#[verus_spec(r =>
    with
        Tracked(steps): Tracked<&mut Ghost<nat>>
    ensures
        match r {
            Some(k) => occurs_at(rest@, needle@, k as int) && forall|j: int|
                0 <= j < k ==> !#[trigger] occurs_at(rest@, needle@, j),
            None => forall|j: int| !#[trigger] occurs_at(rest@, needle@, j),
        },
        match r {
            Some(k) => final(steps)@ <= old(steps)@ + 6 * k + 3 * needle@.len() + 3,
            None => final(steps)@ <= old(steps)@ + 6 * rest@.len() + 3 * needle@.len() + 3,
        },
)]
fn leftmost(rest: &[u8], needle: &[u8]) -> Option<usize> {
    proof_decl! { let ghost given = steps@; }
    let len = rest.len();
    let m = needle.len();
    let mut lo: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            len == rest@.len(),
            m == needle@.len(),
            lo <= len,
            given == old(steps)@,
            steps@ <= given + 3 * lo,
            forall|j: int| 0 <= j < lo ==> !#[trigger] occurs_at(rest@, needle@, j),
        decreases len - lo,
    ))]
    loop {
        let room = len - lo;
        // The window reaches the end of `rest` when `lo + 2m >= room`.
        let reached = m >= room || lo + m >= room - m;
        let e = if reached { room } else { lo + m + m };
        let hay = vstd::slice::slice_subrange(rest, lo, lo + e);
        proof! { *steps = Ghost((steps@ + e + m + 1) as nat); }
        proof! {
            assert(e <= lo + 2 * m);
            assert(e <= room);
        }
        match find(hay, needle) {
            Some(k) => {
                proof! {
                    lemma_window(rest@, needle@, lo as int, e as int, (lo + k) as int);
                    assert forall|j: int| 0 <= j < lo + k implies !#[trigger] occurs_at(
                        rest@,
                        needle@,
                        j,
                    ) by {
                        if lo <= j && occurs_at(rest@, needle@, j) {
                            lemma_window(rest@, needle@, lo as int, e as int, j);
                            assert(occurs_at(hay@, needle@, j - lo));
                        }
                    }
                }
                return Some(lo + k);
            }
            None => {
                if reached {
                    proof! {
                        assert forall|j: int| !#[trigger] occurs_at(rest@, needle@, j) by {
                            if lo <= j && occurs_at(rest@, needle@, j) {
                                lemma_window(rest@, needle@, lo as int, e as int, j);
                                assert(occurs_at(hay@, needle@, j - lo));
                            }
                        }
                    }
                    return None;
                }
                let next = lo + (lo + m + 1);
                proof! {
                    assert forall|j: int| 0 <= j < next implies !#[trigger] occurs_at(
                        rest@,
                        needle@,
                        j,
                    ) by {
                        if lo <= j && occurs_at(rest@, needle@, j) {
                            lemma_window(rest@, needle@, lo as int, e as int, j);
                            assert(occurs_at(hay@, needle@, j - lo));
                        }
                    }
                }
                lo = next;
            }
        }
    }
}

/// Whether `t` matches `texts[0]*texts[1]*…*texts[n - 1]` (the texts read
/// literally), in one pass: the first text starts `t`, each text between
/// stars is found leftmost in what is left, and the last ends `t`. One
/// search per text, each in what the last left.
///
/// `steps` counts the work: a comparison of the first or last text costs one
/// per byte compared and one for the call, and a middle text's search is
/// `leftmost`'s, which costs at most six times where it finds the text (or the
/// length of what is left, when it is absent) plus three times the text and
/// three. A match advances past the text it finds, so the positions add up to
/// at most the length of `t`: the whole is `6 × len + 3 × total + 4 × texts`,
/// linear in `t` and in the texts' total length, whatever their number
/// (`total` is the sum of the texts' lengths).
#[verus_spec(r =>
    with
        Tracked(steps): Tracked<&mut Ghost<nat>>
    requires
        texts@.len() >= 1,
    ensures
        r == wild(starred(views(texts@)), t@),
        final(steps)@ <= old(steps)@ + 6 * t@.len() + 3 * total(views(texts@)) + 4 * texts@.len(),
)]
pub fn texts_match(texts: &[&[u8]], t: &[u8]) -> bool {
    proof_decl! { let ghost tx = views(texts@); }
    proof_decl! { let ghost given = steps@; }
    let count = texts.len();
    let first = texts[0];
    proof! {
        assert(tx[0] == first@);
        lemma_lit_prefix(first@, after(tx, 0), t@);
        assert(tx.take(0).len() == 0);
        lemma_total_take(tx, 0);
        lemma_total_mono(tx, 1);
    }
    proof_with! { Tracked(steps) }
    let call_1 = has_at(t, 0, first);
    if !call_1 {
        return false;
    }
    let mut pos = first.len();
    if count == 1 {
        return pos == t.len();
    }
    let mut i = 1;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            texts@.len() == count,
            tx == views(texts@),
            1 <= i < count,
            pos <= t@.len(),
            wild(starred(tx), t@) == wild(after(tx, i - 1), t@.skip(pos as int)),
            given == old(steps)@,
            steps@ <= given + 6 * pos + 3 * total(tx.take(i as int)) + 4 * i,
        decreases count - i,
    ))]
    while i + 1 < count {
        let text = texts[i];
        let rest = vstd::slice::slice_subrange(t, pos, t.len());
        proof! {
            assert(tx[i as int] == text@);
            assert(rest@ =~= t@.skip(pos as int));
            assert(after(tx, i as int)[0] == None::<u8>);
            lemma_total_take(tx, i as int);
            lemma_total_mono(tx, i + 1);
        }
        proof_with! { Tracked(steps) }
        let call_2 = leftmost(rest, text);
        match call_2 {
            Some(at) => {
                proof! {
                    lemma_leftmost(text@, after(tx, i as int), rest@, at as int);
                    assert(rest@.skip(at + text@.len()) =~= t@.skip(pos + at + text@.len()));
                }
                pos = pos + at + text.len();
            }
            None => {
                proof! {
                    lemma_absent(text@, after(tx, i as int), rest@);
                }
                return false;
            }
        }
        i += 1;
    }
    let last = texts[count - 1];
    proof! {
        assert(tx[count - 1] == last@);
        assert(after(tx, count - 1) =~= Seq::<Option<u8>>::empty());
        assert(after(tx, count - 2) =~= seq![None::<u8>] + lit(last@));
        lemma_last(last@, t@.skip(pos as int));
        lemma_total_take(tx, (count - 1) as int);
        assert(tx.take(count as int) =~= tx);
    }
    if last.len() > t.len() - pos {
        return false;
    }
    proof! {
        lemma_occurs_skip(t@, last@, (t@.len() - last@.len()) as int);
        assert(t@.skip(pos as int).skip(t@.skip(pos as int).len() - last@.len()) =~= t@.skip(
            t@.len() - last@.len(),
        ));
        lemma_occurs_skip(t@.skip(pos as int), last@, t@.skip(pos as int).len() - last@.len());
    }
    proof_with! { Tracked(steps) }
    has_at(t, t.len() - last.len(), last)
}

/// `*` in `pattern` matches any run of characters (including none); every
/// other character matches itself, case and all. The one copy: KQL's column
/// patterns (`project-away Device*`) use it too (#1957).
///
/// The pattern's texts between the stars go to `texts_match`: linear, and
/// it allocates only the texts' list. Proved (#2635): the result is the
/// reference match `wild` of the pattern's bytes, `*` a star. Over UTF-8
/// that is the match by characters: a star's run ends where a literal
/// character starts, and a character's bytes are found only where it is.
/// Its work is at most `6 × (pattern + text + 1)` (`glob_scan`'s contract):
/// linear in the two lengths together.
#[verus_spec(r => ensures r == wild(glob_tokens(pattern.spec_bytes()), text.spec_bytes()))]
pub fn glob_matches(pattern: &str, text: &str) -> bool {
    proof_decl! { let tracked mut steps: Ghost<nat> = Ghost(0); }
    proof_with! { Tracked(&mut steps) }
    glob_scan(pattern, text)
}

/// `glob_matches` with its work counted in `steps`: one per pattern byte read while
/// splitting it at the stars, a check of the first text, and `texts_match`'s
/// `6 × text + 3 × total + 4 × texts`, which with the texts' lengths and the
/// stars between them adding up to the pattern's gives at most
/// `6 × (pattern + text + 1)` in all: linear in the pattern and the text
/// together, not their product (#2635).
#[verus_spec(r =>
    with
        Tracked(steps): Tracked<&mut Ghost<nat>>
    ensures
        r == wild(glob_tokens(pattern.spec_bytes()), text.spec_bytes()),
        final(steps)@ <= old(steps)@ + 6 * (pattern.spec_bytes().len() + text.spec_bytes().len()
            + 1),
)]
#[expect(
    clippy::too_many_lines,
    reason = "one pass over the pattern, with the proof of each step beside it"
)]
fn glob_scan(pattern: &str, text: &str) -> bool {
    proof_decl! { let ghost given = steps@; }
    let p = pattern.as_bytes();
    let t = text.as_bytes();
    let mut texts: Vec<&[u8]> = Vec::new();
    let mut start = 0;
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            p@ == pattern.spec_bytes(),
            t@ == text.spec_bytes(),
            0 <= start <= i <= p@.len(),
            texts@.len() == 0 ==> start == 0,
            total(views(texts@)) + texts@.len() == start,
            given == old(steps)@,
            steps@ <= given + i + if texts@.len() == 0 {
                0
            } else {
                start as int
            },
            glob_tokens(p@.take(i as int)) == (if texts@.len() == 0 {
                lit(p@.subrange(start as int, i as int))
            } else {
                starred(views(texts@)) + seq![None::<u8>] + lit(p@.subrange(start as int, i as int))
            }),
        decreases p@.len() - i,
    ))]
    while i < p.len() {
        proof_decl! { let ghost before = texts@; }
        proof! { *steps = Ghost(steps@ + 1); }
        proof! {
            assert(p@.take(i + 1).drop_last() =~= p@.take(i as int));
            assert(p@.take(i + 1) =~= p@.take(i as int).push(p@[i as int]));
            assert(glob_tokens(p@.take(i + 1)) =~= glob_tokens(p@.take(i as int)).push(
                if p@[i as int] == 42u8 {
                    None::<u8>
                } else {
                    Some(p@[i as int])
                },
            ));
        }
        if p[i] == b'*' {
            let piece = vstd::slice::slice_subrange(p, start, i);
            // A text that does not start with the first piece fails before
            // the list is allocated, as the split did.
            if texts.is_empty() {
                proof_with! { Tracked(steps) }
                let found = has_at(t, 0, piece);
                if !found {
                    proof! {
                        assert(piece@ =~= p@.take(i as int));
                        assert(glob_tokens(p@) =~= glob_tokens(p@.take(i as int)) + glob_tokens(
                            p@.skip(i as int),
                        ));
                        assert(lit(piece@) == glob_tokens(p@.take(i as int)));
                        assert(glob_tokens(p@) == lit(piece@) + glob_tokens(p@.skip(i as int)));
                        lemma_lit_prefix(piece@, glob_tokens(p@.skip(i as int)), t@);
                    }
                    return false;
                }
            }
            texts.push(piece);
            proof! {
                assert(views(texts@) =~= views(before).push(piece@));
                lemma_starred_push(views(before), piece@);
                lemma_total_push(views(before), piece@);
                assert(lit(p@.subrange((i + 1) as int, (i + 1) as int)) =~= Seq::<
                    Option<u8>,
                >::empty());
            }
            start = i + 1;
        } else {
            proof! {
                assert(p@.subrange(start as int, i + 1) =~= p@.subrange(
                    start as int,
                    i as int,
                ).push(p@[i as int]));
                assert(lit(p@.subrange(start as int, i + 1)) =~= lit(
                    p@.subrange(start as int, i as int),
                ).push(Some(p@[i as int])));
            };
        }
        i += 1;
    }
    if texts.is_empty() {
        // No `*`: the pattern is a plain name, and nothing is allocated.
        proof! {
            assert(p@.take(p@.len() as int) =~= p@);
            assert(p@.subrange(0, p@.len() as int) =~= p@);
            assert(lit(p@) + Seq::<Option<u8>>::empty() =~= lit(p@));
            lemma_lit_prefix(p@, Seq::empty(), t@);
            if occurs_at(t@, p@, 0) && t.len() == p.len() {
                assert(t@.skip(p@.len() as int) =~= Seq::<u8>::empty());
            }
        }
        if t.len() != p.len() {
            return false;
        }
        proof_with! { Tracked(steps) }
        let found = has_at(t, 0, p);
        return found;
    }
    let piece = vstd::slice::slice_subrange(p, start, p.len());
    proof_decl! { let ghost before = texts@; }
    texts.push(piece);
    proof! {
        assert(p@.take(p@.len() as int) =~= p@);
        assert(views(texts@) =~= views(before).push(piece@));
        lemma_starred_push(views(before), piece@);
        lemma_total_push(views(before), piece@);
    }
    proof_with! { Tracked(steps) }
    texts_match(texts.as_slice(), t)
}

// The contract: what the code above is proved against. Ghost only, erased from a normal build.
verus! {

/// The reference match of a glob: `p` is a pattern token by token, `None` a
/// star that matches any run of bytes (none too) and `Some(b)` the byte `b`
/// alone.
pub open spec fn wild(p: Seq<Option<u8>>, t: Seq<u8>) -> bool
    decreases p.len() + t.len(),
{
    if p.len() == 0 {
        t.len() == 0
    } else if p[0] is None {
        wild(p.skip(1), t) || (t.len() > 0 && wild(p, t.skip(1)))
    } else {
        t.len() > 0 && p[0] == Some(t[0]) && wild(p.skip(1), t.skip(1))
    }
}

/// The tokens of a pattern written as text: `*` is a star, any other byte
/// is itself.
pub open spec fn glob_tokens(p: Seq<u8>) -> Seq<Option<u8>> {
    p.map_values(
        |b: u8|
            if b == 42u8 {
                None::<u8>
            } else {
                Some(b)
            },
    )
}

/// The tokens of `s` read literally.
pub open spec fn lit(s: Seq<u8>) -> Seq<Option<u8>> {
    s.map_values(|b: u8| Some(b))
}

/// The tokens after text `i` of `texts`: `*texts[i + 1]*…*texts[n - 1]`.
pub open spec fn after(texts: Seq<Seq<u8>>, i: int) -> Seq<Option<u8>>
    decreases texts.len() - i,
{
    if i + 1 >= texts.len() {
        Seq::empty()
    } else {
        seq![None::<u8>] + lit(texts[i + 1]) + after(texts, i + 1)
    }
}

/// `texts[0]*texts[1]*…*texts[n - 1]`: the texts, read literally, joined by
/// stars.
pub open spec fn starred(texts: Seq<Seq<u8>>) -> Seq<Option<u8>> {
    lit(texts[0]) + after(texts, 0)
}

/// The bytes of each slice.
pub open spec fn views(texts: Seq<&[u8]>) -> Seq<Seq<u8>> {
    texts.map_values(|s: &[u8]| s@)
}

/// Whether `needle` is in `haystack` at `k`.
pub open spec fn occurs_at(haystack: Seq<u8>, needle: Seq<u8>, k: int) -> bool {
    0 <= k && k + needle.len() <= haystack.len() && haystack.subrange(k, k + needle.len()) == needle
}

/// Literal bytes first: `t` starts with them and the rest matches what
/// follows.
proof fn lemma_lit_prefix(s: Seq<u8>, q: Seq<Option<u8>>, t: Seq<u8>)
    ensures
        wild(lit(s) + q, t) == (occurs_at(t, s, 0) && wild(q, t.skip(s.len() as int))),
    decreases s.len(),
{
    let p = lit(s) + q;
    if s.len() == 0 {
        assert(p =~= q);
        assert(t.skip(0) =~= t);
        assert(t.subrange(0, 0) =~= s);
    } else {
        assert(p[0] == Some(s[0]));
        assert(p.skip(1) =~= lit(s.skip(1)) + q);
        if t.len() > 0 {
            lemma_lit_prefix(s.skip(1), q, t.skip(1));
            if s.len() <= t.len() {
                assert(t.skip(1).skip(s.len() - 1) =~= t.skip(s.len() as int));
            }
            if occurs_at(t, s, 0) {
                assert(t[0] == t.subrange(0, s.len() as int)[0]);
                assert(t.skip(1).subrange(0, s.len() - 1) =~= t.subrange(0, s.len() as int).skip(
                    1,
                ));
            }
            if t[0] == s[0] && occurs_at(t.skip(1), s.skip(1), 0) {
                assert(t.subrange(0, s.len() as int) =~= seq![t[0]] + t.skip(1).subrange(
                    0,
                    s.len() - 1,
                ));
                assert(s =~= seq![s[0]] + s.skip(1));
            }
        }
    }
}

/// A star then `q` matches `t` when `q` matches the rest of `t` from `j`.
proof fn lemma_star_intro(q: Seq<Option<u8>>, t: Seq<u8>, j: int)
    requires
        0 <= j <= t.len(),
        wild(q, t.skip(j)),
    ensures
        wild(seq![None::<u8>] + q, t),
    decreases j,
{
    let p = seq![None::<u8>] + q;
    assert(p.skip(1) =~= q);
    if j == 0 {
        assert(t.skip(0) =~= t);
    } else {
        assert(t.skip(1).skip(j - 1) =~= t.skip(j));
        lemma_star_intro(q, t.skip(1), j - 1);
    }
}

/// A star then `q` matches `t` only where `q` matches the rest of `t` from
/// some `j`: the witness.
proof fn lemma_star_elim(q: Seq<Option<u8>>, t: Seq<u8>) -> (j: int)
    requires
        wild(seq![None::<u8>] + q, t),
    ensures
        0 <= j <= t.len(),
        wild(q, t.skip(j)),
    decreases t.len(),
{
    let p = seq![None::<u8>] + q;
    assert(p.skip(1) =~= q);
    if wild(q, t) {
        assert(t.skip(0) =~= t);
        0
    } else {
        let j = lemma_star_elim(q, t.skip(1));
        assert(t.skip(1).skip(j) =~= t.skip(1 + j));
        j + 1
    }
}

/// The greedy step: after a star, a text found leftmost at `k` is where to
/// go on from, when a star follows it (a later occurrence leaves less for
/// the rest, which a star can skip anyway).
proof fn lemma_leftmost(s: Seq<u8>, q: Seq<Option<u8>>, u: Seq<u8>, k: int)
    requires
        q.len() > 0,
        q[0] is None,
        occurs_at(u, s, k),
        forall|j: int| 0 <= j < k ==> !#[trigger] occurs_at(u, s, j),
    ensures
        wild(seq![None::<u8>] + lit(s) + q, u) == wild(q, u.skip(k + s.len())),
{
    let p = seq![None::<u8>] + (lit(s) + q);
    assert(seq![None::<u8>] + lit(s) + q =~= p);
    let q2 = q.skip(1);
    assert(q =~= seq![None::<u8>] + q2);
    if wild(p, u) {
        let j = lemma_star_elim(lit(s) + q, u);
        lemma_lit_prefix(s, q, u.skip(j));
        lemma_occurs_skip(u, s, j);
        let j2 = lemma_star_elim(q2, u.skip(j).skip(s.len() as int));
        assert(u.skip(j).skip(s.len() as int).skip(j2) =~= u.skip(k + s.len()).skip(j + j2 - k));
        lemma_star_intro(q2, u.skip(k + s.len()), j + j2 - k);
    }
    if wild(q, u.skip(k + s.len())) {
        lemma_occurs_skip(u, s, k);
        assert(u.skip(k).skip(s.len() as int) =~= u.skip(k + s.len()));
        lemma_lit_prefix(s, q, u.skip(k));
        lemma_star_intro(lit(s) + q, u, k);
    }
}

/// `s` is in `u` at `j` exactly when it is at the start of `u.skip(j)`.
proof fn lemma_occurs_skip(u: Seq<u8>, s: Seq<u8>, j: int)
    requires
        0 <= j <= u.len(),
    ensures
        occurs_at(u, s, j) == occurs_at(u.skip(j), s, 0),
{
    if j + s.len() <= u.len() {
        assert(u.skip(j).subrange(0, s.len() as int) =~= u.subrange(j, j + s.len()));
    }
}

/// After a star, a text that is nowhere in `u` matches nothing.
proof fn lemma_absent(s: Seq<u8>, q: Seq<Option<u8>>, u: Seq<u8>)
    requires
        forall|j: int| !#[trigger] occurs_at(u, s, j),
    ensures
        !wild(seq![None::<u8>] + lit(s) + q, u),
{
    assert(seq![None::<u8>] + lit(s) + q =~= seq![None::<u8>] + (lit(s) + q));
    if wild(seq![None::<u8>] + (lit(s) + q), u) {
        let j = lemma_star_elim(lit(s) + q, u);
        lemma_lit_prefix(s, q, u.skip(j));
        lemma_occurs_skip(u, s, j);
        assert(!occurs_at(u, s, j));
    }
}

/// A star then a last text: `u` ends with the text.
proof fn lemma_last(s: Seq<u8>, u: Seq<u8>)
    ensures
        wild(seq![None::<u8>] + lit(s), u) == (s.len() <= u.len() && occurs_at(
            u,
            s,
            u.len() - s.len(),
        )),
{
    let e = Seq::<Option<u8>>::empty();
    assert(lit(s) + e =~= lit(s));
    if wild(seq![None::<u8>] + lit(s), u) {
        let j = lemma_star_elim(lit(s), u);
        lemma_lit_prefix(s, e, u.skip(j));
        lemma_occurs_skip(u, s, j);
    }
    if s.len() <= u.len() && occurs_at(u, s, u.len() - s.len()) {
        let j = u.len() - s.len();
        lemma_occurs_skip(u, s, j);
        lemma_lit_prefix(s, e, u.skip(j));
        lemma_star_intro(lit(s), u, j);
    }
}

/// The texts after text `i` once a text is added at the end.
pub proof fn lemma_after_push(texts: Seq<Seq<u8>>, s: Seq<u8>, i: int)
    requires
        0 <= i < texts.len(),
    ensures
        after(texts.push(s), i) == after(texts, i) + seq![None::<u8>] + lit(s),
    decreases texts.len() - i,
{
    let t2 = texts.push(s);
    if i + 1 >= texts.len() {
        assert(t2[i + 1] == s);
        assert(after(t2, i + 1) =~= Seq::<Option<u8>>::empty());
        assert(after(t2, i) =~= after(texts, i) + seq![None::<u8>] + lit(s));
    } else {
        lemma_after_push(texts, s, i + 1);
        assert(t2[i + 1] == texts[i + 1]);
        assert(after(t2, i) =~= after(texts, i) + seq![None::<u8>] + lit(s));
    }
}

/// Adding a text at the end: `starred(texts.push(s))` is `starred(texts)`,
/// a star, then `s`; from no text, `s` alone.
pub proof fn lemma_starred_push(texts: Seq<Seq<u8>>, s: Seq<u8>)
    ensures
        starred(texts.push(s)) == (if texts.len() == 0 {
            lit(s)
        } else {
            starred(texts) + seq![None::<u8>] + lit(s)
        }),
{
    let t2 = texts.push(s);
    if texts.len() == 0 {
        assert(t2[0] == s);
        assert(after(t2, 0) =~= Seq::<Option<u8>>::empty());
        assert(starred(t2) =~= lit(s));
    } else {
        lemma_after_push(texts, s, 0);
        assert(t2[0] == texts[0]);
        assert(starred(t2) =~= starred(texts) + seq![None::<u8>] + lit(s));
    }
}

/// The total length of `texts`.
pub open spec fn total(texts: Seq<Seq<u8>>) -> nat
    decreases texts.len(),
{
    if texts.len() == 0 {
        0
    } else {
        total(texts.drop_last()) + texts.last().len()
    }
}

/// Adding a text at the end adds its length.
proof fn lemma_total_push(texts: Seq<Seq<u8>>, s: Seq<u8>)
    ensures
        total(texts.push(s)) == total(texts) + s.len(),
{
    assert(texts.push(s).drop_last() =~= texts);
}

/// The first `i + 1` texts are the first `i` and text `i`.
proof fn lemma_total_take(tx: Seq<Seq<u8>>, i: int)
    requires
        0 <= i < tx.len(),
    ensures
        total(tx.take(i + 1)) == total(tx.take(i)) + tx[i].len(),
{
    assert(tx.take(i + 1).drop_last() =~= tx.take(i));
    assert(tx.take(i + 1).last() == tx[i]);
}

/// A prefix of the texts is no longer in total than all of them.
proof fn lemma_total_mono(tx: Seq<Seq<u8>>, i: int)
    requires
        0 <= i <= tx.len(),
    ensures
        total(tx.take(i)) <= total(tx),
    decreases tx.len() - i,
{
    if i < tx.len() {
        lemma_total_take(tx, i);
        lemma_total_mono(tx, i + 1);
    } else {
        assert(tx.take(i) =~= tx);
    }
}

/// An occurrence in `rest` at `j`, inside the window `[lo, lo + e)`, is an
/// occurrence in the window's text at `j - lo`, and the other way round.
proof fn lemma_window(rest: Seq<u8>, nd: Seq<u8>, lo: int, e: int, j: int)
    requires
        0 <= lo,
        0 <= e,
        lo + e <= rest.len(),
        lo <= j,
        j - lo + nd.len() <= e,
    ensures
        occurs_at(rest, nd, j) == occurs_at(rest.subrange(lo, lo + e), nd, j - lo),
{
    let h = rest.subrange(lo, lo + e);
    assert(h.subrange(j - lo, j - lo + nd.len()) =~= rest.subrange(j, j + nd.len()));
}

} // verus!

fn installed() -> &'static RwLock<Arc<DeclaredDatasets>> {
    static INSTALLED: OnceLock<RwLock<Arc<DeclaredDatasets>>> = OnceLock::new();
    INSTALLED.get_or_init(|| RwLock::new(Arc::new(DeclaredDatasets::default())))
}

/// Use `datasets` for the whole process. `None` (or an empty set) declares
/// nothing, so no name is checked.
pub fn install(datasets: Option<DeclaredDatasets>) {
    *installed()
        .write()
        .unwrap_or_else(|poisoned| poisoned.into_inner()) = Arc::new(datasets.unwrap_or_default());
}

thread_local! {
    /// The datasets this thread uses instead of the installed ones
    /// ([`scope_thread`]).
    static SCOPED: RefCell<Option<Arc<DeclaredDatasets>>> = const { RefCell::new(None) };
}

/// While it lives, [`current`] on its thread returns the datasets
/// [`scope_thread`] gave it; dropping it gives back what the thread used
/// before. It stays on the thread that made it.
#[must_use = "dropping it at once ends the scope at once"]
pub struct ThreadScope {
    previous: Option<Arc<DeclaredDatasets>>,
    /// Not `Send`: the scope belongs to its thread.
    _thread: PhantomData<*const ()>,
}

impl Drop for ThreadScope {
    fn drop(&mut self) {
        let previous = self.previous.take();
        SCOPED.with(|scoped| *scoped.borrow_mut() = previous);
    }
}

/// Use `datasets` on this thread only, whatever is installed, until the
/// returned scope drops. `None` declares nothing.
pub fn scope_thread(datasets: Option<DeclaredDatasets>) -> ThreadScope {
    scope_shared(Arc::new(datasets.unwrap_or_default()))
}

/// [`scope_thread`] with datasets already shared: a run that enters its
/// datasets on every job of a thread pool clones a pointer per job, not the
/// declarations.
pub fn scope_shared(datasets: Arc<DeclaredDatasets>) -> ThreadScope {
    let previous = SCOPED.with(|scoped| scoped.borrow_mut().replace(datasets));
    ThreadScope {
        previous,
        _thread: PhantomData,
    }
}

/// The datasets in use: this thread's ([`scope_thread`]), else the
/// installed ones.
pub fn current() -> Arc<DeclaredDatasets> {
    if let Some(scoped) = SCOPED.with(|scoped| scoped.borrow().clone()) {
        return scoped;
    }
    installed()
        .read()
        .unwrap_or_else(|poisoned| poisoned.into_inner())
        .clone()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn glob() {
        assert!(glob_matches("*_CL", "MyLog_CL"));
        assert!(glob_matches("*_CL", "_CL"));
        assert!(!glob_matches("*_CL", "MyLog_CLX"));
        assert!(glob_matches("logs-*", "logs-azure.signinlogs-*"));
        assert!(!glob_matches("logs-azure.*", "logs-*"));
        assert!(glob_matches("a*b*c", "aXXbYYc"));
        assert!(!glob_matches("a*b*c", "aXXbYY"));
        assert!(glob_matches("exact", "exact"));
        assert!(!glob_matches("exact", "Exact"));
        assert!(glob_matches("*", ""));
        // Multi-byte text, in the pieces and between them.
        assert!(glob_matches("é*😀*é", "é😀😀ééé"));
        assert!(glob_matches("*😀", "é😀"));
        assert!(!glob_matches("é*😀*é", "é😀"));
        assert!(!glob_matches("😀*", "é😀"));
        // The KQL column patterns' cases (`opentide-kql`'s copy, #1957).
        assert!(glob_matches("*", "Anything"));
        assert!(glob_matches("User*", "UserPrincipalName"));
        assert!(glob_matches("User*", "User"));
        assert!(glob_matches("*Id", "TenantId"));
        assert!(glob_matches("Device*Name", "DeviceName"));
        assert!(glob_matches("Device*Name", "DeviceHostName"));
        assert!(glob_matches("a*b*c", "aXbYc"));
        assert!(!glob_matches("User*", "user"));
        assert!(!glob_matches("User*", "AppUser"));
        assert!(!glob_matches("*Id", "Identity"));
        assert!(!glob_matches("a*a", "a"));
        assert!(!glob_matches("a*b*c", "acb"));
        // A `*` is any run of characters, not bytes; everything else,
        // `é` and `😀` included, matches only itself.
        assert!(glob_matches("é*😀", "é😀"));
        assert!(glob_matches("é*😀", "éaé😀😀"));
        assert!(glob_matches("*😀*", "a😀é"));
        assert!(!glob_matches("é*", "e\u{301}"));
        assert!(!glob_matches("é*", "É"));
        assert!(!glob_matches("😀*😀", "😀"));
        assert!(glob_matches("😀**😀", "😀😀"));
        assert!(!glob_matches("", "é"));
        assert!(glob_matches("", ""));
        // A match far into a long text (the search gallops), and a middle
        // text that is nowhere in it.
        let far = format!("{}b", "a".repeat(1000));
        assert!(glob_matches("*b*", &far));
        assert!(glob_matches("a*aab", &far));
        assert!(glob_matches("a*b*b", &format!("{far}b")));
        assert!(!glob_matches("a*aab*", &"a".repeat(1000)));
        assert!(!glob_matches("a*c*b", &far));
        assert!(!glob_matches("a*bb*b", &far));
        assert!(glob_matches("a**b", &far));
    }

    /// The searches of a glob are given at most `6 × (pattern + text + 1)`
    /// bytes, `glob_scan`'s proved bound (#4147), on the input that made
    /// charging each search the whole rest of the text quadratic: many middle
    /// texts, each found at once, against a long text. Given the rest each
    /// time, the 200 searches below are given four million bytes.
    #[test]
    fn a_glob_s_searches_are_linear_in_the_pattern_and_the_text() {
        let given = |pattern: &str, text: &str, expected: bool| {
            let before = SEARCHED.get();
            assert_eq!(glob_matches(pattern, text), expected, "{pattern:?}");
            SEARCHED.get() - before
        };
        let text = "a".repeat(20_000);
        for (pattern, expected) in [
            (format!("{}*b", "*a".repeat(200)), false),
            (format!("{}*", "*a".repeat(200)), true),
            (format!("*{}b*", "a".repeat(30)), false),
            (format!("a*{}*a", "aa*".repeat(100)), true),
        ] {
            let bound = 6 * (pattern.len() + text.len() + 1);
            let work = given(&pattern, &text, expected);
            assert!(work <= bound, "{pattern:?}: {work} > {bound}");
        }
        let far = format!("{}b", "a".repeat(20_000));
        let work = given("*b*", &far, true);
        assert!(work <= 6 * (3 + far.len() + 1), "{work}");
    }

    #[test]
    fn a_thread_scope_applies_to_its_thread_until_it_drops() {
        let declared = |name: &str| current().status("sentinel", name);
        let only = DeclaredDatasets::from_visibility(
            "[[logsources]]\nname = \"ScopedOnlyTable\"\ndescription = \"x\"\nsystem = \"sentinel\"\n",
        )
        .unwrap();
        let outer = scope_thread(Some(only));
        assert_eq!(declared("ScopedOnlyTable"), Declaration::Declared);
        assert_eq!(declared("OtherTable"), Declaration::Undeclared);
        // Another thread keeps the installed datasets.
        let elsewhere = std::thread::spawn(|| {
            current().status("sentinel", "ScopedOnlyTable") == Declaration::Declared
        })
        .join()
        .unwrap();
        assert!(!elsewhere);
        {
            let _inner = scope_thread(None);
            assert_eq!(declared("ScopedOnlyTable"), Declaration::Unchecked);
        }
        assert_eq!(declared("ScopedOnlyTable"), Declaration::Declared);
        drop(outer);
        assert!(SCOPED.with(|scoped| scoped.borrow().is_none()));
    }

    #[test]
    fn opt_in_per_platform() {
        let d = DeclaredDatasets::from_visibility(
            r#"
[[assets]]
name = "Prod"

[[logsources]]
name = "NTANetAnalytics"
description = "VNet flows."
system = "sentinel"

[[logsources]]
name = "*_CL"
description = "Custom tables."
system = "sentinel"

[[logsources]]
name = "WinEventLog:Security"
description = "Security events."
system = "splunk"

[[logsources]]
name = "logs-*"
description = "Integrations."
system = "elastic"

[[logsources]]
name = "Okta"
description = "Not a query platform."
system = "okta"
"#,
        )
        .unwrap();
        use Declaration::*;
        assert_eq!(d.status("sentinel", "NTANetAnalytics"), Declared);
        assert_eq!(d.status("sentinel", "Custom_CL"), Declared);
        assert_eq!(d.status("sentinel", "SigninLogs"), Undeclared);
        assert_eq!(d.status("sentinel", "ntanetanalytics"), Undeclared);
        // Another platform's names never count.
        assert_eq!(d.status("microsoft_defender", "NTANetAnalytics"), Unchecked);
        assert_eq!(d.status("splunk", "wineventlog:security"), Declared);
        assert_eq!(d.status("splunk", "WinEventLog:*"), Declared);
        assert_eq!(d.status("splunk", "syslog"), Undeclared);
        assert_eq!(d.status("elastic", "logs-azure.signinlogs-*"), Declared);
        assert_eq!(d.status("elastic", "winlogbeat-*"), Undeclared);
        assert_eq!(d.status("okta", "Okta"), Unchecked);
        assert_eq!(d.sources("okta").count(), 0);
    }

    #[test]
    fn the_keys_of_0_20_0_declare_nothing() {
        let d = DeclaredDatasets::from_visibility(
            r#"
[[logsources]]
description = "x"
system = "sentinel"
tables = ["SigninLogs"]

[[logsources]]
description = "x"
system = "splunk"
indexes = ["main"]
sourcetypes = ["syslog"]
macros = ["sysmon"]

[[logsources]]
description = "x"
system = "elastic"
indices = ["logs-*"]
data_views = ["x"]
ecs = true
"#,
        )
        .unwrap();
        assert!(d.is_empty(), "{d:?}");
    }

    #[test]
    fn columns_are_keyed_by_name_as_written() {
        let d = DeclaredDatasets::from_visibility(
            r#"
[[logsources]]
name = "Contoso_Audit_CL"
description = "Audit events."
system = "sentinel"

[logsources.columns]
Actor_s = { type = "string", description = "UPN of the account that made the change" }
ResultCode_d = { type = "real" }
NotATable = "string"

[[logsources]]
name = "logs-endpoint.events.*"
description = "Endpoint."
system = "elastic"

[logsources.columns]
"process.name" = { type = "keyword" }
"#,
        )
        .unwrap();
        let with: Vec<&DeclaredSource> = d.sources_with_columns("sentinel").collect();
        assert_eq!(with.len(), 1);
        assert_eq!(with[0].name, "Contoso_Audit_CL");
        assert_eq!(with[0].kind(), DatasetKind::Tables);
        assert_eq!(with[0].description.as_deref(), Some("Audit events."));
        assert_eq!(
            with[0].columns,
            [
                DeclaredColumn {
                    name: "Actor_s".into(),
                    type_name: Some("string".into()),
                    description: Some("UPN of the account that made the change".into()),
                },
                DeclaredColumn {
                    name: "ResultCode_d".into(),
                    type_name: Some("real".into()),
                    description: None,
                },
            ]
        );
        let elastic: Vec<&DeclaredSource> = d.sources_with_columns("elastic").collect();
        assert_eq!(elastic[0].columns[0].name, "process.name");
    }

    const GRAYLOG: &str = r#"
[[logsources]]
name = "Firewall"
description = "Perimeter firewall."
system = "graylog"

[logsources.columns]
fw_zone = { type = "keyword", description = "Zone of the rule" }
Source_IP = { type = "ip" }
NotATable = "keyword"

[[logsources]]
name = "No columns"
description = "x"
system = "graylog"

[[logsources]]
description = "No name"
system = "graylog"

[logsources.columns]
orphan = { type = "keyword" }

[[logsources]]
name = "Proxy"
description = "x"
system = "graylog"

[logsources.columns]
proxy_action = { type = "text" }

[[logsources]]
name = "Audit_CL"
description = "x"
system = "sentinel"

[logsources.columns]
Actor_s = { type = "string" }
"#;

    #[test]
    fn graylog_columns_are_kept_in_log_source_then_key_order_and_nothing_else_changes() {
        let d = DeclaredDatasets::from_visibility(GRAYLOG).unwrap();
        let column = |name: &str, type_name: &str, description: Option<&str>| DeclaredColumn {
            name: name.into(),
            type_name: Some(type_name.into()),
            description: description.map(Into::into),
        };
        let fields: Vec<(&str, &DeclaredColumn)> = d.declared_fields("graylog").collect();
        assert_eq!(
            fields,
            [
                ("Firewall", &column("Source_IP", "ip", None)),
                (
                    "Firewall",
                    &column("fw_zone", "keyword", Some("Zone of the rule"))
                ),
                ("Proxy", &column("proxy_action", "text", None)),
            ]
        );
        // No dataset of graylog: nothing the dataset checks read changes.
        assert!(d.names("graylog").is_empty());
        assert!(!d.declares("graylog"));
        assert_eq!(d.status("graylog", "Firewall"), Declaration::Unchecked);
        assert_eq!(d.sources("graylog").count(), 0);
        assert_eq!(d.sources_with_columns("graylog").count(), 0);
        // Another system's columns never appear under graylog, nor the reverse.
        assert_eq!(d.declared_fields("sentinel").count(), 0);
        assert!(!d.declares_field("graylog", "Actor_s"));
        assert!(!d.declares_field("sentinel", "fw_zone"));
        assert_eq!(d.names("sentinel"), ["Audit_CL"]);
        assert_eq!(
            d.sources_with_columns("sentinel").next().unwrap().columns[0].name,
            "Actor_s"
        );
    }

    #[test]
    fn a_declared_field_matches_exactly_and_case_sensitively() {
        let d = DeclaredDatasets::from_visibility(GRAYLOG).unwrap();
        assert!(d.declares_field("graylog", "fw_zone"));
        assert!(d.declares_field("graylog", "Source_IP"));
        assert!(d.declares_field("graylog", "proxy_action"));
        assert!(!d.declares_field("graylog", "source_ip"));
        assert!(!d.declares_field("graylog", "FW_ZONE"));
        assert!(!d.declares_field("graylog", "fw_zon"));
        assert!(!d.declares_field("graylog", "fw_zone "));
        assert!(!d.declares_field("graylog", ""));
        // A column of a log source without a name, or a malformed one, is out.
        assert!(!d.declares_field("graylog", "orphan"));
        assert!(!d.declares_field("graylog", "NotATable"));
        assert!(!d.declares_field("splunk", "fw_zone"));
    }

    #[test]
    fn graylog_fields_alone_make_the_set_non_empty() {
        assert!(
            !DeclaredDatasets::from_visibility(GRAYLOG)
                .unwrap()
                .is_empty()
        );
        let only = DeclaredDatasets::from_visibility(
            "[[logsources]]\nname = \"n\"\ndescription = \"x\"\nsystem = \"graylog\"\n\
             [logsources.columns]\nf = { type = \"keyword\" }\n",
        )
        .unwrap();
        assert!(!only.is_empty());
        assert!(only.declares_field("graylog", "f"));
        assert_ne!(only, DeclaredDatasets::default());
        assert_eq!(only.clone(), only);
        // A graylog log source with a name but no columns contributes nothing.
        let bare = DeclaredDatasets::from_visibility(
            "[[logsources]]\nname = \"n\"\ndescription = \"x\"\nsystem = \"graylog\"\n",
        )
        .unwrap();
        assert_eq!(bare.declared_fields("graylog").count(), 0);
        // A nameless one is skipped entirely.
        let nameless = DeclaredDatasets::from_visibility(
            "[[logsources]]\ndescription = \"x\"\nsystem = \"graylog\"\n\
             [logsources.columns]\nf = { type = \"keyword\" }\n",
        )
        .unwrap();
        assert!(nameless.is_empty());
        assert!(DeclaredDatasets::from_names([("graylog", &["x"][..])]).is_empty());
    }

    #[test]
    fn empty_and_invalid() {
        assert!(DeclaredDatasets::from_visibility("").unwrap().is_empty());
        assert!(
            DeclaredDatasets::from_visibility(
                "[[logsources]]\nname = \"  \"\ndescription = \"x\"\nsystem = \"sentinel\"\n"
            )
            .unwrap()
            .is_empty()
        );
        // The parser's own words, as the text always was.
        let broken = "[[logsources]\n";
        let error = DeclaredDatasets::from_visibility(broken).unwrap_err();
        let expected = toml::from_str::<toml::Table>(broken).unwrap_err();
        assert_eq!(error.to_string(), expected.to_string());
        assert_eq!(error, VisibilityError::NotToml(expected));
    }

    #[test]
    fn a_union_knows_the_columns_of_both() {
        let a = DeclaredDatasets::from_names([("sentinel", &["A_CL"][..])]);
        let b = DeclaredDatasets::from_names([("sentinel", &["B_CL", "A_CL"][..])]);
        let both = a.union(&b);
        assert_eq!(both.sources.len(), 2);
        assert_eq!(both.platforms["sentinel"], ["A_CL", "B_CL"]);
        assert_eq!(b.union(&DeclaredDatasets::default()), b);
    }

    #[test]
    fn a_union_holds_each_field_declaration_once() {
        let fields = |name: &str| {
            DeclaredDatasets::from_visibility(&format!(
                "[[logsources]]\nname = \"{name}\"\nsystem = \"graylog\"\n\
                 [logsources.columns.{name}_field]\ntype = \"keyword\"\n"
            ))
            .unwrap()
        };
        let both = fields("a").union(&fields("b")).union(&fields("a"));
        let names: Vec<&str> = both.field_sources.iter().map(|s| s.name.as_str()).collect();
        assert_eq!(names, ["a", "b"]);
    }

    #[test]
    fn a_byte_order_mark_is_skipped() {
        let d = DeclaredDatasets::from_visibility(
            "\u{feff}[[logsources]]\nname = \"SigninLogs\"\ndescription = \"x\"\nsystem = \"sentinel\"\n",
        )
        .unwrap();
        assert_eq!(d.status("sentinel", "SigninLogs"), Declaration::Declared);
    }
}
