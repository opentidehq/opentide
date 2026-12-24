//! The built-in platforms: one table, [`PLATFORMS`], that every crate reads
//! its platform lists from.
//!
//! A row says what a platform is (its identifier, label and model), how a
//! deployment state addresses its rules, what opentide does with it (deploy,
//! check a query on a tenant, run a query) and which query languages and
//! query-file suffixes it brings. Every list of platforms opentide prints or
//! walks (`--platform`'s choices, `setup`, `info`, the checklists, the
//! deploy plan, messages) is in the table's order.
//!
//! Adding a platform is one row here plus its modules (the model in
//! `objects::platform`, its compiler, its connector). The dispatch that names
//! a module per platform (a `match` on the identifier, a clap value) stays
//! with that module; each consumer's tests check it covers every row.
//!
//! Proved with Verus (#2613, `.agents/skills/verus/SKILL.md`): the table has
//! [`COUNT`] rows, no two with one identifier, row `i` is
//! [`PlatformId::ALL`]'s `i`-th platform and every variant is in `ALL` at its
//! own position; [`PlatformId::parse`] gives a platform exactly for its
//! identifier, so `parse(p.as_str()) == Some(p)`; [`is_canonical_decimal`]
//! accepts exactly the decimals without sign or leading zero;
//! [`ExternalId::shape_problem`] is `None` exactly for an id in its shape (a
//! pattern's match is the `regex` crate's, trusted); and
//! [`state_platforms`] is the rows whose [`ExternalId`] is not
//! [`ExternalId::None`], in order. None of them can panic. A normal build
//! erases the specs and proofs.

use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;

/// How a deployment state records the remote rule a platform's deployer
/// created.
#[verus_verify]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ExternalId {
    /// The deployer does not address rules by a vendor id: no state.
    None,
    /// A canonical decimal integer (no sign, no leading zero).
    Int,
    /// Text, matching `pattern` when the platform names one.
    Text {
        /// The shape a stored id has, if any: Bitdefender's, Graylog's,
        /// Exabeam's and Google SecOps' ids have one; CrowdStrike's are free
        /// text.
        pattern: Option<IdPattern>,
    },
}

/// The shape of a platform's text ids: a regular
/// expression the whole id matches, and how messages name it.
#[verus_verify]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct IdPattern {
    /// The regular expression, matched against the whole id.
    pub regex: &'static str,
    /// The shape in words, as a message says what the id is not
    /// ("24 lower-case hex digits").
    pub shape: &'static str,
}

/// The shape a stored external id lacks ([`ExternalId::shape_problem`]).
#[verus_verify]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum IdShape {
    /// A canonical decimal integer: no sign, no leading zero.
    CanonicalDecimal,
    /// The whole id matches this pattern.
    Pattern(IdPattern),
}

#[verus_verify]
impl ExternalId {
    /// Whether the deployer addresses rules by a vendor id the deployment
    /// state keeps ([`state_platforms`]).
    #[verus_spec(r => ensures r == !(self is None))]
    pub const fn is_stored(self) -> bool {
        match self {
            Self::None => false,
            Self::Int | Self::Text { .. } => true,
        }
    }

    /// What a stored id `text` lacks to be one of these, or `None` when it is
    /// one (or the platform stores none). An empty id is the caller's to
    /// refuse first: each says so in its own words.
    #[verus_spec(r =>
        ensures
            r == (if self.in_shape(text) {
                None
            } else {
                self.wanted()
            }),
    )]
    pub fn shape_problem(self, text: &str) -> Option<IdShape> {
        match self {
            Self::Int => {
                if is_canonical_decimal(text) {
                    None
                } else {
                    Some(IdShape::CanonicalDecimal)
                }
            }
            Self::Text {
                pattern: Some(pattern),
            } => {
                if matches_whole(pattern.regex, text) {
                    None
                } else {
                    Some(IdShape::Pattern(pattern))
                }
            }
            Self::Text { pattern: None } | Self::None => None,
        }
    }

    /// The shape a number given as an id is not, when the platform's ids are
    /// patterned text (`"<id> is a number, not <shape>"`); `None` when a
    /// number is stored as its decimal text.
    pub const fn refuses_number(self) -> Option<IdPattern> {
        match self {
            Self::Text { pattern } => pattern,
            Self::Int | Self::None => None,
        }
    }
}

/// Whether `text` is a canonical decimal integer (no sign, no leading zero).
#[verus_spec(r => ensures r == canonical_decimal(text.spec_bytes()))]
pub fn is_canonical_decimal(text: &str) -> bool {
    let bytes = text.as_bytes();
    if bytes.is_empty() {
        proof! { assert(seq![0x30u8].len() == 1); }
        return false;
    }
    if bytes[0] == b'0' {
        proof! { assert(bytes.len() == 1 ==> bytes@ == seq![0x30u8]); }
        return bytes.len() == 1;
    }
    proof! { assert(seq![0x30u8][0] == 0x30); }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= i <= bytes.len(),
            bytes@ == text.spec_bytes(),
            bytes@ != seq![0x30u8],
            forall|j: int| 0 <= j < i ==> 0x30 <= #[trigger] bytes@[j] <= 0x39,
        decreases bytes.len() - i,
    ))]
    while i < bytes.len() {
        if bytes[i] < b'0' || bytes[i] > b'9' {
            proof! { assert(!(0x30 <= bytes@[i as int] <= 0x39)); }
            return false;
        }
        i += 1;
    }
    true
}

/// Whether the whole of `text` matches `pattern`. The table's patterns are
/// compiled once; a pattern that does not compile matches nothing (the tests
/// compile every row's). Trusted: the `regex` crate's match, which
/// `whole_match` names (`docs/internal/proofs.md`).
#[verus_verify(external_body)]
#[verus_spec(r => ensures r == whole_match(pattern@, text@))]
fn matches_whole(pattern: &'static str, text: &str) -> bool {
    compiled_match(pattern, text)
}

/// How a backtest obtained its count (`specs/backtest.md`, Fidelity), and the
/// fidelity a platform targets.
#[verus_verify]
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum Fidelity {
    /// The platform's own engine replayed the rule over the window.
    Native,
    /// opentide replayed every run and applied the platform's alert model.
    Replayed,
    /// Anything less: a sample of runs, a streaming rule approximated by a
    /// search, a span past retention, or time functions that could not be
    /// rebased.
    Estimated,
}

/// A platform's `backtest` capability: the column of the capability matrix.
#[verus_verify]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum BacktestSupport {
    /// No backtest exists for the platform: its rules are `unsupported`
    /// (HarfangLab, Sysdig, Bitdefender).
    Unsupported,
    /// The fidelity the platform targets; no backtester has shipped, so the
    /// capability still reads `no`. A platform whose backtester, recorded
    /// answers and semantics fixtures have not all landed is here; none is
    /// now.
    Pending(Fidelity),
    /// A backtester has shipped at this fidelity (the epic's last issue,
    /// #3667, flipped the eleven that have one).
    Available(Fidelity),
}

/// How a platform realises an exclusion (exclusions 1.0, "Modes per
/// platform").
#[verus_verify]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ExclusionMode {
    /// Compiled into the query or the rule's own filters.
    Inline,
    /// The vendor's per-rule exception (Sysdig).
    Native,
}

/// A platform's `exclusions` capability: the Exclusions column of the
/// capability matrix.
#[verus_verify]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ExclusionSupport {
    /// The platform cannot take an exclusion (Bitdefender): an entry that
    /// applies is `exclusion_unsupported` for good.
    Unsupported,
    /// The specification gives the platform this mode, and this opentide does
    /// not compile it yet: an entry that applies is `exclusion_unsupported`
    /// until it does.
    Pending(ExclusionMode),
    /// Compiled, in this mode.
    Available(ExclusionMode),
}

/// One built-in platform.
#[verus_verify]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[expect(
    clippy::struct_excessive_bools,
    reason = "a row of capabilities, each one independent of the others"
)]
pub struct Platform {
    /// The identifier: the key under a rule's `configurations` and the
    /// configuration's `platforms`, and the `--platform` value.
    pub id: &'static str,
    /// The label the wizard and `info` show (`platform_label`).
    pub label: &'static str,
    /// The `[platform] name` of the bundled configuration file.
    pub configuration_name: &'static str,
    /// The block model's name in messages (`SentinelConfig`).
    pub config_class: &'static str,
    /// How the deployment state records its remote rules.
    pub external_id: ExternalId,
    /// Whether its deployer finds a rule by its opentide marker before it
    /// creates one (#4228, contract items 1 and 3): a rule with no recorded
    /// id on a tenant is looked up there and adopted when one carries the
    /// marker, so a run that cannot keep the id it gets (a pull request's
    /// staging deploy) may create. Only a row whose [`ExternalId`] is not
    /// [`ExternalId::None`] can adopt; each platform's connector turns it on
    /// with the listing that finds its marker.
    pub adopts_by_marker: bool,
    /// Whether opentide deploys to it.
    pub deploys: bool,
    /// Whether its request body is built from the rule alone, with no tenant
    /// (`OFFLINE_COMPILERS`).
    pub compiles_offline: bool,
    /// Whether a tenant checks its queries (`QUERY_VALIDATION_PLATFORMS`).
    pub live_check: bool,
    /// Whether `opentide query` runs on it.
    pub query_runner: bool,
    /// The languages its query runner takes, the default first
    /// (`PLATFORM_LANGUAGES`).
    pub runner_languages: &'static [&'static str],
    /// The languages the engine parses for it offline
    /// (`OFFLINE_QUERY_LANGUAGES`); empty when it parses none.
    pub offline_languages: &'static [&'static str],
    /// The extensions of a query file in its languages.
    pub query_file_suffixes: &'static [&'static str],
    /// Whether `opentide backtest` replays its rules, and how faithfully
    /// (`specs/backtest.md`, Platforms). `Pending` until the platform's
    /// backtester, recorded answers and semantics fixtures land; `Available`
    /// once they have.
    pub backtest: BacktestSupport,
    /// How its rules take exclusions, and whether opentide compiles them
    /// (`specs/exclusions.md`, "Modes per platform"). A platform whose mode
    /// covers one kind of rule only (HarfangLab's Sigma, not YARA; Elastic's,
    /// not machine learning) says that mode.
    pub exclusions: ExclusionSupport,
}

/// How many platforms are built in.
#[verus_verify]
pub const COUNT: usize = 14;

/// A built-in platform, by name: what code matches on in place of its
/// identifier's text. Its variants are [`PLATFORMS`]'s rows, in their order.
/// A platform plugin's identifier is none of them (`PlatformId::parse` gives
/// `None`).
#[verus_verify]
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum PlatformId {
    /// `sentinel`: Microsoft Sentinel.
    Sentinel,
    /// `microsoft_defender`: Microsoft Defender.
    MicrosoftDefender,
    /// `splunk`: Splunk Enterprise Security.
    Splunk,
    /// `sentinel_one`: SentinelOne.
    SentinelOne,
    /// `crowdstrike`: CrowdStrike Falcon.
    Crowdstrike,
    /// `harfanglab`: HarfangLab.
    Harfanglab,
    /// `carbon_black_cloud`: Carbon Black Cloud.
    CarbonBlackCloud,
    /// `elastic`: Elastic Security.
    Elastic,
    /// `sysdig`: Sysdig Secure.
    Sysdig,
    /// `bitdefender`: Bitdefender GravityZone.
    Bitdefender,
    /// `graylog`: Graylog.
    Graylog,
    /// `exabeam`: Exabeam New-Scale SIEM.
    Exabeam,
    /// `google_secops`: Google Security Operations.
    GoogleSecops,
    /// `datadog`: Datadog Cloud SIEM.
    Datadog,
}

#[verus_verify]
impl PlatformId {
    /// Every built-in platform, in [`PLATFORMS`]'s order.
    pub const ALL: [Self; COUNT] = [
        Self::Sentinel,
        Self::MicrosoftDefender,
        Self::Splunk,
        Self::SentinelOne,
        Self::Crowdstrike,
        Self::Harfanglab,
        Self::CarbonBlackCloud,
        Self::Elastic,
        Self::Sysdig,
        Self::Bitdefender,
        Self::Graylog,
        Self::Exabeam,
        Self::GoogleSecops,
        Self::Datadog,
    ];

    /// Its row of [`PLATFORMS`].
    #[verus_spec(r => ensures r.id@ == written(self))]
    pub const fn spec(self) -> &'static Platform {
        proof! {
            lemma_all_in_order();
        }
        &PLATFORMS[self as usize]
    }

    /// The identifier: the key under a rule's `configurations`, the
    /// configuration's `platforms` and the `--platform` value.
    #[verus_spec(r => ensures r@ == written(self))]
    pub const fn as_str(self) -> &'static str {
        self.spec().id
    }

    /// The built-in platform `id` names; `None` for any other text, a
    /// plugin's identifier included. With [`PlatformId::as_str`]'s contract,
    /// `parse(p.as_str()) == Some(p)` for every platform.
    #[verus_spec(r => ensures forall|p: Self| #[trigger] written(p) == id@ <==> r == Some(p))]
    pub fn parse(id: &str) -> Option<Self> {
        proof! {
            lemma_written_unique();
            lemma_all_in_order();
        }
        let all = Self::ALL;
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                0 <= i <= COUNT,
                all == Self::ALL,
                forall|j: int| 0 <= j < i ==> written(#[trigger] all[j]) != id@,
            decreases COUNT - i,
        ))]
        while i < COUNT {
            if all[i].as_str() == id {
                return Some(all[i]);
            }
            i += 1;
        }
        proof! {
            assert forall|p: Self| #[trigger] written(p) != id@ by {
                assert(all[index(p)] == p);
            }
        }
        None
    }
}

/// `storing(rows)`.
#[verus_spec(r => ensures r@ == storing(rows@))]
fn stored_ids(rows: &[Platform]) -> Vec<&'static str> {
    let mut out = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= i <= rows.len(),
            out@ == storing(rows@.take(i as int)),
        decreases rows.len() - i,
    ))]
    while i < rows.len() {
        proof! { assert(rows@.take(i + 1).drop_last() == rows@.take(i as int)); }
        if rows[i].external_id.is_stored() {
            out.push(rows[i].id);
        }
        i += 1;
    }
    proof! { assert(rows@.take(rows.len() as int) == rows@); }
    out
}

/// The platforms whose deployer addresses the remote rule by a vendor id kept
/// in the deployment state, in the table's order: exactly the rows whose
/// [`ExternalId`] is not [`ExternalId::None`] (`storing`, proved).
#[verus_verify]
pub fn state_platforms() -> Vec<&'static str> {
    stored_ids(PLATFORMS)
}

// The contract: what the code above is proved against. Ghost only, erased from a normal build.
verus! {

/// Whether `bytes` are a canonical decimal integer: `0`, or a digit `1` to
/// `9` and then any ASCII digits. No sign, no leading zero, nothing else.
pub open spec fn canonical_decimal(bytes: Seq<u8>) -> bool {
    ||| bytes == seq![0x30u8]
    ||| bytes.len() > 0 && 0x31 <= bytes[0] <= 0x39 && forall|i: int|
        0 <= i < bytes.len() ==> 0x30 <= #[trigger] bytes[i] <= 0x39
}

/// Whether the whole of `text` matches the regular expression `pattern`, as
/// the `regex` crate matches it: named, not modelled
/// (`docs/internal/proofs.md`).
pub uninterp spec fn whole_match(pattern: Seq<char>, text: Seq<char>) -> bool;

impl ExternalId {
    /// Whether `text` has the shape of these ids: a canonical decimal for
    /// [`ExternalId::Int`], a whole match of the pattern for patterned text,
    /// any text otherwise.
    pub open spec fn in_shape(self, text: &str) -> bool {
        match self {
            Self::Int => canonical_decimal(text.spec_bytes()),
            Self::Text { pattern: Some(pattern) } => whole_match(pattern.regex@, text@),
            Self::Text { pattern: None } | Self::None => true,
        }
    }

    /// The shape a text that is not `in_shape` lacks.
    pub open spec fn wanted(self) -> Option<IdShape> {
        match self {
            Self::Int => Some(IdShape::CanonicalDecimal),
            Self::Text { pattern: Some(pattern) } => Some(IdShape::Pattern(pattern)),
            Self::Text { pattern: None } | Self::None => None,
        }
    }
}

/// Every built-in platform, in the one order every list of them takes.
///
/// Proved of the rows (`cargo xtask verify`): there are [`COUNT`], row `i`
/// holds the identifier [`PlatformId::ALL`]'s `i`-th variant is written for,
/// and no two rows share an identifier. A row moved, added or removed
/// without [`PlatformId`] following fails verification.
pub exec const PLATFORMS: &[Platform]
    ensures
        PLATFORMS@.len() == COUNT,
        forall|i: int|
            0 <= i < COUNT ==> #[trigger] PLATFORMS@[i].id@ == written(PlatformId::ALL[i]),
        forall|i: int, j: int|
            0 <= i < j < COUNT ==> #[trigger] PLATFORMS@[i].id@ != #[trigger] PLATFORMS@[j].id@,
{
    proof {
        lemma_written_unique();
        lemma_all_in_order();
    }
    &[
        Platform {
            id: "sentinel",
            label: "Microsoft Sentinel",
            configuration_name: "Microsoft Sentinel",
            config_class: "SentinelConfig",
            external_id: ExternalId::None,
            adopts_by_marker: false,
            deploys: true,
            compiles_offline: true,
            live_check: true,
            query_runner: true,
            runner_languages: &["kql"],
            offline_languages: &["kql"],
            query_file_suffixes: &["kql"],
            backtest: BacktestSupport::Available(Fidelity::Replayed),
            exclusions: ExclusionSupport::Available(ExclusionMode::Inline),
        },
        Platform {
            id: "microsoft_defender",
            label: "Microsoft Defender",
            configuration_name: "Microsoft Defender",
            config_class: "MicrosoftDefenderConfig",
            external_id: ExternalId::None,
            adopts_by_marker: false,
            deploys: true,
            compiles_offline: false,
            live_check: true,
            query_runner: true,
            runner_languages: &["kql"],
            offline_languages: &["kql"],
            query_file_suffixes: &["kql"],
            backtest: BacktestSupport::Available(Fidelity::Replayed),
            exclusions: ExclusionSupport::Available(ExclusionMode::Inline),
        },
        Platform {
            id: "splunk",
            label: "Splunk Enterprise Security",
            configuration_name: "Splunk Enterprise",
            config_class: "SplunkConfig",
            external_id: ExternalId::None,
            adopts_by_marker: false,
            deploys: true,
            compiles_offline: false,
            live_check: true,
            query_runner: true,
            runner_languages: &["spl"],
            offline_languages: &["spl"],
            query_file_suffixes: &["spl"],
            backtest: BacktestSupport::Available(Fidelity::Replayed),
            exclusions: ExclusionSupport::Available(ExclusionMode::Inline),
        },
        Platform {
            id: "sentinel_one",
            label: "SentinelOne",
            configuration_name: "Sentinel One",
            config_class: "SentinelOneConfig",
            external_id: ExternalId::Int,
            adopts_by_marker: true,
            deploys: true,
            compiles_offline: false,
            live_check: true,
            query_runner: true,
            runner_languages: &["powerquery"],
            // A rule's bodies are S1QL 2.0 (`condition.single_event.query`, the
            // correlation sub-queries), and a `.s1ql` file. A hunt is a
            // PowerQuery pipeline, the same engine's `search` profile, and
            // so is what `--live` runs.
            offline_languages: &["s1ql"],
            query_file_suffixes: &["s1ql"],
            backtest: BacktestSupport::Available(Fidelity::Estimated),
            exclusions: ExclusionSupport::Pending(ExclusionMode::Inline),
        },
        Platform {
            id: "crowdstrike",
            label: "CrowdStrike Falcon",
            configuration_name: "Crowdstrike Falcon Correlation Rules",
            config_class: "CrowdstrikeConfig",
            external_id: ExternalId::Text { pattern: None },
            adopts_by_marker: true,
            deploys: true,
            compiles_offline: false,
            live_check: false,
            query_runner: true,
            runner_languages: &["cql"],
            offline_languages: &["cql"],
            query_file_suffixes: &["cql"],
            backtest: BacktestSupport::Available(Fidelity::Replayed),
            exclusions: ExclusionSupport::Pending(ExclusionMode::Inline),
        },
        Platform {
            id: "harfanglab",
            label: "HarfangLab",
            configuration_name: "HarfangLab",
            config_class: "HarfangLabConfig",
            // Per kind (harfanglab-1.0 1.18): a YARA file's id is the tenant's and is kept;
            // a Sigma rule keeps none (`opentide_compile::plan::keeps_no_id`).
            external_id: ExternalId::Text { pattern: None },
            adopts_by_marker: true,
            deploys: true,
            compiles_offline: false,
            live_check: false,
            query_runner: true,
            runner_languages: &["telemetry"],
            // harfanglab-1.0 1.2: its YARA (the HarfangLab profile), and `.yar`
            // and `.yara` files, checked offline as YARA-X 1.x compiles them
            // (#1225), YARA-X-only syntax refused under the profile. Its Sigma
            // (the `harfanglab` dialect of sigma-1.0, #1561): `.sigma` files, and,
            // on this platform alone, `.yml` and `.yaml` files (`TIDE_SUFFIXES`).
            offline_languages: &["yara", "sigma"],
            query_file_suffixes: &["yar", "yara", "sigma", "yml", "yaml"],
            backtest: BacktestSupport::Unsupported,
            exclusions: ExclusionSupport::Pending(ExclusionMode::Inline),
        },
        Platform {
            id: "carbon_black_cloud",
            label: "Carbon Black Cloud",
            configuration_name: "Carbon Black Cloud Enterprise EDR",
            config_class: "CarbonBlackConfig",
            external_id: ExternalId::None,
            adopts_by_marker: false,
            deploys: true,
            compiles_offline: false,
            live_check: true,
            query_runner: true,
            runner_languages: &["lucene"],
            offline_languages: &["lucene"],
            query_file_suffixes: &["lucene"],
            backtest: BacktestSupport::Available(Fidelity::Estimated),
            exclusions: ExclusionSupport::Available(ExclusionMode::Inline),
        },
        Platform {
            id: "elastic",
            label: "Elastic Security",
            configuration_name: "Elastic Security",
            config_class: "ElasticConfig",
            external_id: ExternalId::None,
            adopts_by_marker: false,
            deploys: true,
            compiles_offline: true,
            live_check: true,
            query_runner: true,
            runner_languages: &["esql", "eql", "lucene", "kuery"],
            offline_languages: &["esql", "eql", "kuery", "lucene"],
            query_file_suffixes: &["esql", "eql", "kuery", "lucene"],
            backtest: BacktestSupport::Available(Fidelity::Native),
            exclusions: ExclusionSupport::Available(ExclusionMode::Inline),
        },
        Platform {
            id: "sysdig",
            label: "Sysdig Secure",
            configuration_name: "Sysdig Secure",
            config_class: "SysdigConfig",
            external_id: ExternalId::Int,
            // Rules found by their marker tag before a create (sysdig-1.1, Pull-request staging).
            adopts_by_marker: true,
            deploys: true,
            compiles_offline: true,
            live_check: false,
            query_runner: false,
            runner_languages: &[],
            offline_languages: &["falco"],
            query_file_suffixes: &["falco"],
            backtest: BacktestSupport::Unsupported,
            exclusions: ExclusionSupport::Pending(ExclusionMode::Native),
        },
        Platform {
            id: "bitdefender",
            label: "Bitdefender GravityZone",
            configuration_name: "Bitdefender GravityZone",
            config_class: "BitdefenderConfig",
            external_id: ExternalId::Text {
                pattern: Some(
                    IdPattern { regex: "[0-9a-f]{24}", shape: "24 lower-case hex digits" },
                ),
            },
            adopts_by_marker: true,
            deploys: true,
            // The createCustomRule request, without the tenant's targets.
            compiles_offline: true,
            live_check: false,
            query_runner: false,
            runner_languages: &[],
            // A YARA signature, under the Bitdefender profile.
            offline_languages: &["yara"],
            query_file_suffixes: &["yar", "yara"],
            backtest: BacktestSupport::Unsupported,
            exclusions: ExclusionSupport::Unsupported,
        },
        Platform {
            id: "graylog",
            label: "Graylog",
            configuration_name: "Graylog",
            config_class: "GraylogConfig",
            external_id: ExternalId::Text {
                pattern: Some(
                    IdPattern { regex: "[0-9a-f]{24}", shape: "24 lower-case hex digits" },
                ),
            },
            // The tag `opentide.<uuid>` (7.2 and later) or the description's last
            // line `opentide: <uuid>`, found in the unfiltered definitions listing
            // (graylog-1.0, "Pull-request staging").
            adopts_by_marker: true,
            deploys: true,
            compiles_offline: true,
            live_check: true,
            query_runner: true,
            runner_languages: &["lucene"],
            // Lucene in the engine's Graylog dialect (graylog-1.0, "Query
            // dialect"): Elastic's checks and Graylog's own.
            offline_languages: &["lucene"],
            query_file_suffixes: &["lucene"],
            backtest: BacktestSupport::Available(Fidelity::Replayed),
            exclusions: ExclusionSupport::Available(ExclusionMode::Inline),
        },
        Platform {
            id: "exabeam",
            label: "Exabeam New-Scale SIEM",
            configuration_name: "Exabeam New-Scale SIEM",
            config_class: "ExabeamConfig",
            // The rule UUID Exabeam assigns, kept lower-case and canonical.
            external_id: ExternalId::Text {
                pattern: Some(
                    IdPattern {
                        regex: "[0-9a-f]{8}-[0-9a-f]{4}-[0-9a-f]{4}-[0-9a-f]{4}-[0-9a-f]{12}",
                        shape: "a canonical lower-case UUID (8-4-4-4-12 hex digits)",
                    },
                ),
            },
            // The last non-empty line of the rule's description, `opentide: <uuid>`,
            // found in the tenant's unfiltered rule listing (exabeam-1.0 1.3,
            // "Pull-request staging").
            adopts_by_marker: true,
            deploys: true,
            compiles_offline: true,
            live_check: true,
            query_runner: true,
            runner_languages: &["exabeam"],
            // The sequence filters, profile `rule`, and a `.exabeam` file or an
            // `system: exabeam` hunt, profile `search` (exabeam-1.0).
            offline_languages: &["exabeam"],
            query_file_suffixes: &["exabeam"],
            backtest: BacktestSupport::Available(Fidelity::Replayed),
            exclusions: ExclusionSupport::Pending(ExclusionMode::Inline),
        },
        Platform {
            id: "google_secops",
            label: "Google Security Operations",
            configuration_name: "Google Security Operations",
            config_class: "GoogleSecopsConfig",
            // google-secops-1.0: the rule id, never a revision (`@v_…`) or a
            // resource name.
            external_id: ExternalId::Text {
                pattern: Some(
                    IdPattern {
                        regex: "ru_[0-9a-f]{8}-[0-9a-f]{4}-[0-9a-f]{4}-[0-9a-f]{4}-[0-9a-f]{12}",
                        shape:
                            "ru_ and a lower-case UUID (ru_cfc80c6b-f918-42ed-8d5c-9518c13586c1)",
                    },
                ),
            },
            adopts_by_marker: true,
            deploys: true,
            compiles_offline: true,
            live_check: true,
            query_runner: true,
            runner_languages: &["yaral"],
            // The offline YARA-L check arrives with the engine import (E1).
            offline_languages: &["yaral"],
            query_file_suffixes: &["yaral", "yl2"],
            backtest: BacktestSupport::Available(Fidelity::Native),
            exclusions: ExclusionSupport::Available(ExclusionMode::Inline),
        },
        Platform {
            id: "datadog",
            label: "Datadog Cloud SIEM",
            configuration_name: "Datadog Cloud SIEM",
            config_class: "DatadogConfig",
            // The rule id Datadog assigns. Its format is unverified (RFC
            // rfc-datadog-cloud-siem.md §8.5, open question 4), so no pattern
            // refuses a real shard.
            external_id: ExternalId::Text { pattern: None },
            // The `opentide_uuid:<uuid>` tag, found in the org's rule listing
            // (datadog-1.0 1.6, "Pull-request staging").
            adopts_by_marker: true,
            deploys: true,
            compiles_offline: true,
            live_check: true,
            query_runner: true,
            runner_languages: &["datadog"],
            // A block's queries, profile `rule`, and a `.datadog` file or a
            // `system: datadog` hunt, profile `search` (RFC §6.1).
            offline_languages: &["datadog"],
            query_file_suffixes: &["datadog"],
            backtest: BacktestSupport::Available(Fidelity::Estimated),
            exclusions: ExclusionSupport::Available(ExclusionMode::Inline),
        },
    ]
}

/// The identifier variant `p` is written for: its row of [`PLATFORMS`]
/// holds it.
pub open spec fn written(p: PlatformId) -> Seq<char> {
    match p {
        PlatformId::Sentinel => "sentinel"@,
        PlatformId::MicrosoftDefender => "microsoft_defender"@,
        PlatformId::Splunk => "splunk"@,
        PlatformId::SentinelOne => "sentinel_one"@,
        PlatformId::Crowdstrike => "crowdstrike"@,
        PlatformId::Harfanglab => "harfanglab"@,
        PlatformId::CarbonBlackCloud => "carbon_black_cloud"@,
        PlatformId::Elastic => "elastic"@,
        PlatformId::Sysdig => "sysdig"@,
        PlatformId::Bitdefender => "bitdefender"@,
        PlatformId::Graylog => "graylog"@,
        PlatformId::Exabeam => "exabeam"@,
        PlatformId::GoogleSecops => "google_secops"@,
        PlatformId::Datadog => "datadog"@,
    }
}

/// The variant's position: its row of [`PLATFORMS`].
pub open spec fn index(p: PlatformId) -> int {
    p as int
}

/// No two variants are written for one identifier.
proof fn lemma_written_unique()
    ensures
        forall|a: PlatformId, b: PlatformId| #[trigger]
            written(a) == #[trigger] written(b) ==> a == b,
{
    reveal_strlit("sentinel");
    reveal_strlit("microsoft_defender");
    reveal_strlit("splunk");
    reveal_strlit("sentinel_one");
    reveal_strlit("crowdstrike");
    reveal_strlit("harfanglab");
    reveal_strlit("carbon_black_cloud");
    reveal_strlit("elastic");
    reveal_strlit("sysdig");
    reveal_strlit("bitdefender");
    reveal_strlit("graylog");
    reveal_strlit("exabeam");
    reveal_strlit("google_secops");
    reveal_strlit("datadog");
}

/// [`PlatformId::ALL`] holds the variants in their order: entry `i` is the
/// variant at position `i`, and every variant is at its own position.
proof fn lemma_all_in_order()
    ensures
        forall|i: int| 0 <= i < COUNT ==> index(#[trigger] PlatformId::ALL[i]) == i,
        forall|p: PlatformId| 0 <= #[trigger] index(p) < COUNT && PlatformId::ALL[index(p)] == p,
{
}

/// The identifiers of `rows` whose deployer keeps a vendor id in the
/// deployment state (an [`ExternalId`] other than [`ExternalId::None`]), in
/// the rows' order.
pub open spec fn storing(rows: Seq<Platform>) -> Seq<&'static str>
    decreases rows.len(),
{
    if rows.len() == 0 {
        Seq::empty()
    } else if rows.last().external_id is None {
        storing(rows.drop_last())
    } else {
        storing(rows.drop_last()).push(rows.last().id)
    }
}

} // verus!

/// Whether the whole of `text` matches `pattern`, each pattern compiled once
/// ([`matches_whole`]).
fn compiled_match(pattern: &'static str, text: &str) -> bool {
    use std::collections::HashMap;
    use std::sync::{LazyLock, Mutex};
    static COMPILED: LazyLock<Mutex<HashMap<&'static str, Option<regex::Regex>>>> =
        LazyLock::new(|| Mutex::new(HashMap::new()));
    let Ok(mut compiled) = COMPILED.lock() else {
        return anchored(pattern).is_some_and(|regex| regex.is_match(text));
    };
    compiled
        .entry(pattern)
        .or_insert_with(|| anchored(pattern))
        .as_ref()
        .is_some_and(|regex| regex.is_match(text))
}

/// `pattern`, anchored at both ends.
fn anchored(pattern: &str) -> Option<regex::Regex> {
    regex::Regex::new(&format!("^(?:{pattern})$")).ok()
}

impl Platform {
    /// The languages the engine parses for it offline; `None` when it parses
    /// none of its queries.
    pub fn offline(&self) -> Option<&'static [&'static str]> {
        (!self.offline_languages.is_empty()).then_some(self.offline_languages)
    }
}

impl Fidelity {
    /// Every fidelity, from the most faithful.
    pub const ALL: [Self; 3] = [Self::Native, Self::Replayed, Self::Estimated];

    /// Its name, as `--json` prints it (`specs/backtest.md`, Fidelity).
    pub const fn name(self) -> &'static str {
        match self {
            Self::Native => "native",
            Self::Replayed => "replayed",
            Self::Estimated => "estimated",
        }
    }

    /// The fidelity named `name`; `None` for any other text.
    pub fn parse(name: &str) -> Option<Self> {
        Self::ALL
            .into_iter()
            .find(|fidelity| fidelity.name() == name)
    }
}

impl std::fmt::Display for Fidelity {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(self.name())
    }
}

impl<'de> serde::Deserialize<'de> for Fidelity {
    fn deserialize<D: serde::Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        let text = String::deserialize(deserializer)?;
        Self::parse(&text).ok_or_else(|| {
            serde::de::Error::unknown_variant(&text, &["native", "replayed", "estimated"])
        })
    }
}

impl serde::Serialize for Fidelity {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        serializer.serialize_str(self.name())
    }
}

impl ExclusionSupport {
    /// The mode the specification gives the platform; `None` where it takes
    /// no exclusion.
    pub const fn mode(self) -> Option<ExclusionMode> {
        match self {
            Self::Unsupported => None,
            Self::Pending(mode) | Self::Available(mode) => Some(mode),
        }
    }

    /// Whether this opentide compiles the platform's exclusions: only
    /// [`ExclusionSupport::Available`].
    pub const fn is_available(self) -> bool {
        matches!(self, Self::Available(_))
    }

    /// The mode as `--json` and the plan spell it: `inline`, `native` or
    /// `unsupported`.
    pub const fn mode_name(self) -> &'static str {
        match self.mode() {
            Some(ExclusionMode::Inline) => "inline",
            Some(ExclusionMode::Native) => "native",
            None => "unsupported",
        }
    }

    /// The state as `--json` spells it: `unsupported`, `pending` (a mode this
    /// opentide does not compile yet) or `available`.
    pub const fn state(self) -> &'static str {
        match self {
            Self::Unsupported => "unsupported",
            Self::Pending(_) => "pending",
            Self::Available(_) => "available",
        }
    }
}

impl BacktestSupport {
    /// The fidelity the platform targets or ships; `None` where it has no
    /// backtest.
    pub const fn fidelity(self) -> Option<Fidelity> {
        match self {
            Self::Unsupported => None,
            Self::Pending(fidelity) | Self::Available(fidelity) => Some(fidelity),
        }
    }

    /// Whether a backtester has shipped: only [`BacktestSupport::Available`].
    /// A `Pending` platform reads `no (target: <fidelity>)` in the capability
    /// matrix, a platform with nothing to replay plain `no`.
    pub const fn is_available(self) -> bool {
        matches!(self, Self::Available(_))
    }

    /// The state as `--json` and the docs' tables spell it: `unsupported`,
    /// `pending` (a target fidelity, no backtester shipped) or `available`.
    pub const fn state(self) -> &'static str {
        match self {
            Self::Unsupported => "unsupported",
            Self::Pending(_) => "pending",
            Self::Available(_) => "available",
        }
    }
}

/// Every identifier, in the table's order.
pub const IDS: [&str; COUNT] = {
    let mut out = [""; COUNT];
    let mut index = 0;
    while index < COUNT {
        out[index] = PLATFORMS[index].id;
        index += 1;
    }
    out
};

impl std::fmt::Display for PlatformId {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(self.as_str())
    }
}

/// Text that names no built-in platform: a plugin's identifier, a typo, or
/// an identifier in another case (`Sentinel`). It carries the text as given.
#[derive(Debug, Clone, PartialEq, Eq, thiserror::Error)]
#[error("{0:?} is not a built-in platform")]
pub struct UnknownPlatform(pub String);

impl std::str::FromStr for PlatformId {
    type Err = UnknownPlatform;

    /// [`PlatformId::parse`], with the text kept in the error.
    fn from_str(id: &str) -> Result<Self, Self::Err> {
        Self::parse(id).ok_or_else(|| UnknownPlatform(id.to_owned()))
    }
}

/// Written as its identifier (`"sentinel_one"`), as `configurations` and
/// `platforms` hold it.
impl serde::Serialize for PlatformId {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        serializer.serialize_str(self.as_str())
    }
}

/// Read from its identifier, exactly: any other text, a plugin's included,
/// is an `unknown variant` error listing the built-in identifiers.
impl<'de> serde::Deserialize<'de> for PlatformId {
    fn deserialize<D: serde::Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        struct Visitor;

        impl serde::de::Visitor<'_> for Visitor {
            type Value = PlatformId;

            fn expecting(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
                f.write_str("a built-in platform identifier")
            }

            fn visit_str<E: serde::de::Error>(self, id: &str) -> Result<PlatformId, E> {
                PlatformId::parse(id).ok_or_else(|| E::unknown_variant(id, &IDS))
            }
        }

        deserializer.deserialize_str(Visitor)
    }
}

/// The identifier of a platform plugin: text that names no built-in platform.
/// Only [`PlatformKey`] makes one, so it never holds a built-in identifier.
#[derive(Debug, Clone, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct PluginId(String);

impl PluginId {
    /// The identifier, as the configuration's `platforms` table keys it.
    pub fn as_str(&self) -> &str {
        &self.0
    }
}

impl std::fmt::Display for PluginId {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(&self.0)
    }
}

/// A platform a run reaches: a built-in one, or a platform plugin's. Code
/// that serves plugins as well as the built-in platforms (the plan, the dry
/// run, the deploy, the modifiers) takes it in place of the identifier's
/// text; code for built-in platforms alone takes [`PlatformId`].
///
/// Every text is a key: a built-in identifier reads as
/// [`PlatformKey::BuiltIn`], any other text (`Sentinel` included) as
/// [`PlatformKey::Plugin`]. [`FromStr`](std::str::FromStr), `Display` and
/// serde round-trip the text exactly.
#[derive(Debug, Clone, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum PlatformKey {
    /// A row of [`PLATFORMS`].
    BuiltIn(PlatformId),
    /// A platform plugin's identifier.
    Plugin(PluginId),
}

impl PlatformKey {
    /// The key `id` names: the built-in platform, else a plugin's.
    pub fn new(id: &str) -> Self {
        PlatformId::parse(id).map_or_else(|| Self::Plugin(PluginId(id.to_owned())), Self::BuiltIn)
    }

    /// The identifier: the key under a rule's `configurations` and the
    /// configuration's `platforms`.
    pub fn as_str(&self) -> &str {
        match self {
            Self::BuiltIn(platform) => platform.as_str(),
            Self::Plugin(plugin) => plugin.as_str(),
        }
    }

    /// The built-in platform, if it is one.
    pub const fn builtin(&self) -> Option<PlatformId> {
        match self {
            Self::BuiltIn(platform) => Some(*platform),
            Self::Plugin(_) => None,
        }
    }
}

impl From<PlatformId> for PlatformKey {
    fn from(platform: PlatformId) -> Self {
        Self::BuiltIn(platform)
    }
}

impl std::fmt::Display for PlatformKey {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(self.as_str())
    }
}

impl std::str::FromStr for PlatformKey {
    type Err = std::convert::Infallible;

    /// [`PlatformKey::new`]: every text names a platform.
    fn from_str(id: &str) -> Result<Self, Self::Err> {
        Ok(Self::new(id))
    }
}

/// Written as its identifier, as [`PlatformId`] is.
impl serde::Serialize for PlatformKey {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        serializer.serialize_str(self.as_str())
    }
}

/// Read from any string ([`PlatformKey::new`]).
impl<'de> serde::Deserialize<'de> for PlatformKey {
    fn deserialize<D: serde::Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        struct Visitor;

        impl serde::de::Visitor<'_> for Visitor {
            type Value = PlatformKey;

            fn expecting(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
                f.write_str("a platform identifier")
            }

            fn visit_str<E: serde::de::Error>(self, id: &str) -> Result<PlatformKey, E> {
                Ok(PlatformKey::new(id))
            }
        }

        deserializer.deserialize_str(Visitor)
    }
}

/// The platform `id` names, if it is built in.
pub fn get(id: &str) -> Option<&'static Platform> {
    PLATFORMS.iter().find(|platform| platform.id == id)
}

/// Whether `id` names a built-in platform.
pub fn is_builtin(id: &str) -> bool {
    get(id).is_some()
}

/// The platforms `keep` selects, in the table's order.
pub fn select(keep: impl Fn(&Platform) -> bool) -> Vec<&'static Platform> {
    PLATFORMS.iter().filter(|platform| keep(platform)).collect()
}

/// The identifiers of the platforms `keep` selects, in the table's order.
pub fn ids_where(keep: impl Fn(&Platform) -> bool) -> Vec<&'static str> {
    select(keep)
        .into_iter()
        .map(|platform| platform.id)
        .collect()
}

/// Every identifier, in the table's order.
pub fn ids() -> Vec<&'static str> {
    IDS.to_vec()
}

/// Whether `id`'s external id is a canonical decimal integer.
pub fn has_integer_id(id: &str) -> bool {
    get(id).is_some_and(|platform| platform.external_id == ExternalId::Int)
}

/// Whether Sysdig's Falco definitions (`[[macros]]` and `[[lists]]`, keyed by
/// kind, name and append) are created in a run that cannot persist state
/// (#4228, #4383): a pull-request run looks each up by its key and records
/// what it creates in the tenant's inflight record (sysdig-falco 1.3,
/// "Pull-request staging"). Their own switch, apart from Sysdig's rules
/// ([`adopts_by_marker`]); off, their creates in such a run keep
/// `deployment_state_unpersisted`.
pub const SYSDIG_FALCO_ADOPTS_BY_NAME: bool = true;

/// Whether Splunk's search macros (keyed by app, name and arity) are created
/// in a run that cannot persist state (#4228, #4383), apart from Splunk's
/// rules: a pull-request run reads each identity first and records what it
/// creates in the tenant's inflight record (splunk-macros 1.2, "Pull-request
/// staging"). Off, their creates in such a run keep
/// `deployment_state_unpersisted`.
pub const SPLUNK_MACROS_ADOPTS_BY_NAME: bool = true;

/// Whether built-in platform `id` adopts a rule by its opentide marker before
/// it creates one ([`Platform::adopts_by_marker`]). A platform that is not
/// built in (a plugin's) does not: it keeps today's refusals.
pub fn adopts_by_marker(id: &str) -> bool {
    get(id).is_some_and(|platform| platform.adopts_by_marker)
}

/// How platform `id` stores its external ids. A platform that is not built
/// in (a plugin's) stores free text: its ids are its own.
pub fn external_id_kind(id: &str) -> ExternalId {
    get(id).map_or(ExternalId::Text { pattern: None }, |platform| {
        platform.external_id
    })
}

/// What the stored id `text` of built-in platform `id` lacks
/// ([`ExternalId::shape_problem`]); `None` for a valid id or a platform that
/// is not built in (a plugin's ids are its own).
pub fn external_id_problem(id: &str, text: &str) -> Option<IdShape> {
    external_id_kind(id).shape_problem(text)
}

/// The extensions that are Tide's: a rule file, never a query file by its
/// suffix. A platform may still list one in its `query_file_suffixes` (`validate
/// query --platform harfanglab` reads `.yml` and `.yaml` as Sigma), and then
/// only on that platform ([`query_file_suffixes_of`]).
pub const TIDE_SUFFIXES: [&str; 2] = ["yml", "yaml"];

/// The extensions of a query file, each one query in the language it names:
/// every row's suffixes, the first time each appears, but Tide's own
/// (`TIDE_SUFFIXES`), which only a platform that names them reads as queries.
pub fn query_file_suffixes() -> Vec<&'static str> {
    let mut suffixes: Vec<&'static str> = Vec::new();
    for suffix in PLATFORMS
        .iter()
        .flat_map(|platform| platform.query_file_suffixes)
    {
        if !suffixes.contains(suffix) && !TIDE_SUFFIXES.contains(suffix) {
            suffixes.push(suffix);
        }
    }
    suffixes
}

/// The extensions of a query file on platform `id`: its own suffixes, with
/// Tide's among them where the platform names them, and the platform-free ones
/// ([`query_file_suffixes`]) when `id` is `None` or not a built-in platform.
pub fn query_file_suffixes_of(id: Option<&str>) -> Vec<&'static str> {
    let mut suffixes = query_file_suffixes();
    if let Some(platform) = id.and_then(get) {
        for suffix in platform.query_file_suffixes {
            if !suffixes.contains(suffix) {
                suffixes.push(suffix);
            }
        }
    }
    suffixes
}

#[cfg(test)]
mod tests {
    /// Each variant names its own row, in the table's order, and only the
    /// table's identifiers parse.
    #[test]
    fn platform_ids_are_the_tables_rows() {
        for (index, platform) in super::PlatformId::ALL.into_iter().enumerate() {
            assert_eq!(platform.as_str(), super::PLATFORMS[index].id);
            assert_eq!(
                super::PlatformId::parse(super::PLATFORMS[index].id),
                Some(platform)
            );
            assert_eq!(platform.to_string(), super::IDS[index]);
        }
        assert_eq!(super::PlatformId::parse("my_plugin"), None);
        assert_eq!(super::PlatformId::parse("Sentinel"), None);
    }

    /// `FromStr`, `Display` and serde round-trip every identifier exactly;
    /// anything else (a plugin's id, another case, padding, non-ASCII text)
    /// is refused, its text kept in the error.
    #[test]
    fn platform_ids_round_trip_through_text_and_serde() {
        use super::{PlatformId, UnknownPlatform};
        for platform in PlatformId::ALL {
            let text = platform.to_string();
            assert_eq!(text.parse::<PlatformId>(), Ok(platform));
            let json = serde_json::to_string(&platform).unwrap();
            assert_eq!(json, format!("\"{text}\""));
            assert_eq!(serde_json::from_str::<PlatformId>(&json).unwrap(), platform);
        }
        for unknown in [
            "",
            "my_plugin",
            "Sentinel",
            "SENTINEL",
            " sentinel",
            "sentinel ",
            "sentinel-one",
            "sentinél",
            "😀",
            "sentinel\u{0}",
        ] {
            assert_eq!(
                unknown.parse::<PlatformId>(),
                Err(UnknownPlatform(unknown.to_owned()))
            );
            let json = serde_json::to_string(unknown).unwrap();
            let error = serde_json::from_str::<PlatformId>(&json).unwrap_err();
            assert!(error.to_string().contains("unknown variant"), "{error}");
        }
        assert_eq!(
            "sentinél".parse::<PlatformId>().unwrap_err().to_string(),
            "\"sentinél\" is not a built-in platform"
        );
        assert!(serde_json::from_str::<PlatformId>("1").is_err());
    }

    /// A built-in identifier is a built-in key, any other text a plugin's;
    /// `FromStr`, `Display` and serde round-trip both exactly, non-ASCII
    /// text included.
    #[test]
    fn platform_keys_round_trip_built_in_and_plugin_ids() {
        use super::{PlatformId, PlatformKey};
        let round_trip = |text: &str| {
            let key: PlatformKey = text.parse().unwrap();
            assert_eq!(key, PlatformKey::new(text));
            assert_eq!(key.as_str(), text);
            assert_eq!(key.to_string(), text);
            let json = serde_json::to_string(&key).unwrap();
            assert_eq!(json, serde_json::to_string(text).unwrap());
            assert_eq!(serde_json::from_str::<PlatformKey>(&json).unwrap(), key);
            key
        };
        for platform in PlatformId::ALL {
            let key = round_trip(platform.as_str());
            assert_eq!(key, PlatformKey::BuiltIn(platform));
            assert_eq!(key, PlatformKey::from(platform));
            assert_eq!(key.builtin(), Some(platform));
        }
        for plugin in [
            "my_plugin",
            "Sentinel",
            " sentinel",
            "sentinel-one",
            "sentinél",
            "😀",
            "",
        ] {
            let key = round_trip(plugin);
            assert!(matches!(&key, PlatformKey::Plugin(id) if id.as_str() == plugin));
            assert_eq!(key.builtin(), None);
        }
        assert!(serde_json::from_str::<PlatformKey>("1").is_err());
    }

    use super::{
        COUNT, ExternalId, IDS, PLATFORMS, ids, ids_where, query_file_suffixes,
        query_file_suffixes_of, state_platforms,
    };

    #[test]
    fn every_platform_is_listed_once_in_the_tables_order() {
        let mut distinct = ids();
        distinct.sort_unstable();
        distinct.dedup();
        assert_eq!(distinct.len(), COUNT, "identifiers are distinct");
        assert_eq!(IDS.to_vec(), ids());
    }

    #[test]
    fn the_one_order_is_the_tables() {
        assert_eq!(
            ids(),
            [
                "sentinel",
                "microsoft_defender",
                "splunk",
                "sentinel_one",
                "crowdstrike",
                "harfanglab",
                "carbon_black_cloud",
                "elastic",
                "sysdig",
                "bitdefender",
                "graylog",
                "exabeam",
                "google_secops",
                "datadog"
            ]
        );
    }

    #[test]
    fn the_capability_lists_are_in_the_tables_order() {
        // The platforms whose external ids the state stores (a message quotes them).
        assert_eq!(
            state_platforms(),
            [
                "sentinel_one",
                "crowdstrike",
                "harfanglab",
                "sysdig",
                "bitdefender",
                "graylog",
                "exabeam",
                "google_secops",
                "datadog"
            ]
        );
        assert_eq!(
            ids_where(|p| p.external_id == ExternalId::Int),
            ["sentinel_one", "sysdig"]
        );
        assert_eq!(
            ids_where(|p| p.live_check),
            [
                "sentinel",
                "microsoft_defender",
                "splunk",
                "sentinel_one",
                "carbon_black_cloud",
                "elastic",
                "graylog",
                "exabeam",
                "google_secops",
                "datadog"
            ]
        );
        assert_eq!(ids_where(|p| p.query_runner).len(), PLATFORMS.len() - 2);
        assert_eq!(
            ids_where(|p| p.compiles_offline),
            [
                "sentinel",
                "elastic",
                "sysdig",
                "bitdefender",
                "graylog",
                "exabeam",
                "google_secops",
                "datadog"
            ]
        );
        assert_eq!(
            query_file_suffixes(),
            [
                "kql", "spl", "s1ql", "cql", "yar", "yara", "sigma", "lucene", "esql", "eql",
                "kuery", "falco", "exabeam", "yaral", "yl2", "datadog"
            ]
        );
        // `.yml` and `.yaml` are Tide's: a query file on HarfangLab alone.
        assert_eq!(
            query_file_suffixes_of(Some("harfanglab")),
            [
                "kql", "spl", "s1ql", "cql", "yar", "yara", "sigma", "lucene", "esql", "eql",
                "kuery", "falco", "exabeam", "yaral", "yl2", "datadog", "yml", "yaml"
            ]
        );
        assert_eq!(
            query_file_suffixes_of(Some("elastic")),
            query_file_suffixes()
        );
        assert_eq!(query_file_suffixes_of(None), query_file_suffixes());
    }

    #[test]
    fn the_platforms_that_adopt_by_marker_keep_ids_and_no_plugin_does() {
        // Each connector's pull request adds its own platform here (#4228).
        assert_eq!(
            super::ids_where(|platform| platform.adopts_by_marker),
            [
                "sentinel_one",
                "crowdstrike",
                "harfanglab",
                "sysdig",
                "bitdefender",
                "graylog",
                "exabeam",
                "google_secops",
                "datadog"
            ]
        );
        for platform in super::PLATFORMS {
            assert_eq!(
                super::adopts_by_marker(platform.id),
                platform.adopts_by_marker,
                "{}",
                platform.id
            );
            // A platform that keeps no id has nothing to adopt.
            assert!(
                !platform.adopts_by_marker || platform.external_id.is_stored(),
                "{}",
                platform.id
            );
        }
        assert!(!super::adopts_by_marker("acme"));
    }

    #[test]
    fn a_graylog_id_is_24_lower_case_hex() {
        use super::{IdShape, external_id_problem};
        assert!(!super::has_integer_id("graylog"));
        assert_eq!(
            external_id_problem("graylog", "65f1c0ffee0123456789abcd"),
            None
        );
        for bad in ["65F1C0FFEE0123456789ABCD", "65f1c0ffee0123456789abc", "12"] {
            assert_eq!(
                external_id_problem("graylog", bad),
                Some(IdShape::Pattern(super::IdPattern {
                    regex: "[0-9a-f]{24}",
                    shape: "24 lower-case hex digits",
                })),
                "{bad}"
            );
        }
    }

    #[test]
    fn a_stored_id_has_its_platforms_shape() {
        use super::{IdPattern, IdShape, anchored, external_id_kind, external_id_problem};
        const HEX: IdPattern = IdPattern {
            regex: "[0-9a-f]{24}",
            shape: "24 lower-case hex digits",
        };
        let int = ExternalId::Int;
        assert_eq!(int.shape_problem("17"), None);
        assert_eq!(int.shape_problem("0"), None);
        for bad in ["017", "-1", "+1", "1.0", "x"] {
            assert_eq!(
                int.shape_problem(bad),
                Some(IdShape::CanonicalDecimal),
                "{bad}"
            );
        }
        let free = ExternalId::Text { pattern: None };
        assert_eq!(free.shape_problem("anything at all"), None);
        let hex = ExternalId::Text { pattern: Some(HEX) };
        assert_eq!(hex.shape_problem("0123456789abcdef01234567"), None);
        // The whole id matches, not a part of it.
        for bad in [
            "0123456789abcdef0123456",
            "x0123456789abcdef01234567",
            "0123456789ABCDEF01234567",
        ] {
            assert_eq!(hex.shape_problem(bad), Some(IdShape::Pattern(HEX)), "{bad}");
        }
        let a_or_b = IdPattern {
            regex: "a|b",
            shape: "a or b",
        };
        let either = ExternalId::Text {
            pattern: Some(a_or_b),
        };
        assert_eq!(either.shape_problem("ab"), Some(IdShape::Pattern(a_or_b)));
        assert_eq!(either.shape_problem("b"), None);
        assert_eq!(ExternalId::None.shape_problem(""), None);
        // Through the table: built-in rows only.
        assert_eq!(
            external_id_problem("sysdig", "012"),
            Some(IdShape::CanonicalDecimal)
        );
        assert_eq!(external_id_problem("crowdstrike", "012"), None);
        assert_eq!(external_id_problem("acme", "012"), None);
        // A number is refused only where ids are patterned text.
        assert_eq!(hex.refuses_number(), Some(HEX));
        assert_eq!(free.refuses_number(), None);
        assert_eq!(int.refuses_number(), None);
        assert_eq!(external_id_kind("acme"), free);
        for platform in PLATFORMS {
            if let ExternalId::Text {
                pattern: Some(pattern),
            } = platform.external_id
            {
                assert!(
                    anchored(pattern.regex).is_some(),
                    "{}: {pattern:?}",
                    platform.id
                );
                assert!(!pattern.shape.is_empty(), "{}", platform.id);
            }
        }
    }

    #[test]
    fn every_platform_model_is_registered_under_its_class() {
        let models = crate::objects::platform::PLATFORM_CONFIG_MODELS;
        let registered: Vec<(&str, &str)> = models.iter().map(|m| (m.key, m.model)).collect();
        let table: Vec<(&str, &str)> = PLATFORMS.iter().map(|p| (p.id, p.config_class)).collect();
        assert_eq!(registered, table);
    }

    #[test]
    fn every_bundled_configuration_names_its_platform() {
        for platform in PLATFORMS {
            let text =
                crate::configuration::bundled::text(&format!("platforms/{}.toml", platform.id))
                    .unwrap_or_else(|| panic!("{} has a bundled configuration", platform.id));
            let name = format!("name = \"{}\"", platform.configuration_name);
            assert!(text.contains(&name), "{}: {name}", platform.id);
        }
    }

    /// #1614: `offline` is the row's languages, and `None` for a platform
    /// the engine parses nothing of (none now: SentinelOne's rule bodies are
    /// S1QL, #1562).
    #[test]
    fn offline_is_the_rows_languages_or_none() {
        let offline = |id: &str| super::get(id).unwrap().offline();
        assert_eq!(offline("sentinel_one"), Some(&["s1ql"][..]));
        assert_eq!(offline("sentinel"), Some(&["kql"][..]));
        // harfanglab-1.0: YARA first (the default), then its Sigma dialect.
        assert_eq!(offline("harfanglab"), Some(&["yara", "sigma"][..]));
        assert_eq!(offline("bitdefender"), Some(&["yara"][..]));
        assert_eq!(
            offline("elastic"),
            Some(&["esql", "eql", "kuery", "lucene"][..])
        );
        for platform in super::PLATFORMS {
            assert_eq!(
                platform.offline().is_none(),
                platform.offline_languages.is_empty(),
                "{}",
                platform.id
            );
        }
    }

    #[test]
    fn a_support_names_its_state_and_its_fidelity() {
        use super::{BacktestSupport as B, Fidelity as F};
        assert_eq!(B::Unsupported.state(), "unsupported");
        assert_eq!(B::Pending(F::Native).state(), "pending");
        assert_eq!(B::Available(F::Estimated).state(), "available");
        assert_eq!(B::Unsupported.fidelity(), None);
        assert_eq!(B::Pending(F::Replayed).fidelity(), Some(F::Replayed));
        assert_eq!(B::Available(F::Native).fidelity(), Some(F::Native));
    }

    /// The capability column: the three platforms with nothing to replay are
    /// `Unsupported`, the other eleven have shipped at the fidelity of
    /// `specs/backtest.md` (Platforms).
    #[test]
    fn the_backtest_column_is_the_specs_target_fidelity() {
        use super::{BacktestSupport as B, Fidelity as F};
        let targets = [
            ("sentinel", B::Available(F::Replayed)),
            ("microsoft_defender", B::Available(F::Replayed)),
            ("splunk", B::Available(F::Replayed)),
            ("sentinel_one", B::Available(F::Estimated)),
            ("crowdstrike", B::Available(F::Replayed)),
            ("harfanglab", B::Unsupported),
            ("carbon_black_cloud", B::Available(F::Estimated)),
            ("elastic", B::Available(F::Native)),
            ("sysdig", B::Unsupported),
            ("bitdefender", B::Unsupported),
            ("graylog", B::Available(F::Replayed)),
            ("exabeam", B::Available(F::Replayed)),
            ("google_secops", B::Available(F::Native)),
            ("datadog", B::Available(F::Estimated)),
        ];
        assert_eq!(targets.len(), super::COUNT);
        for (id, expected) in targets {
            assert_eq!(super::get(id).unwrap().backtest, expected, "{id}");
        }
        let unsupported = super::PLATFORMS
            .iter()
            .filter(|platform| platform.backtest == B::Unsupported)
            .count();
        assert_eq!(unsupported, 3);
        let available = super::PLATFORMS
            .iter()
            .filter(|platform| platform.backtest.is_available())
            .count();
        assert_eq!(available, 11);
    }

    #[test]
    fn a_support_names_its_fidelity_and_whether_it_shipped() {
        use super::{BacktestSupport as B, Fidelity as F};
        assert_eq!(B::Unsupported.fidelity(), None);
        assert_eq!(B::Pending(F::Native).fidelity(), Some(F::Native));
        assert_eq!(B::Available(F::Estimated).fidelity(), Some(F::Estimated));
        assert!(!B::Unsupported.is_available());
        assert!(!B::Pending(F::Replayed).is_available());
        assert!(B::Available(F::Replayed).is_available());
    }

    #[test]
    fn a_fidelity_names_itself_and_parses_back() {
        use super::Fidelity as F;
        for (fidelity, name) in F::ALL.into_iter().zip(["native", "replayed", "estimated"]) {
            assert_eq!(fidelity.name(), name);
            assert_eq!(fidelity.to_string(), name);
            assert_eq!(F::parse(name), Some(fidelity));
            assert_eq!(
                serde_json::to_string(&fidelity).unwrap(),
                format!("\"{name}\"")
            );
        }
        for bad in ["", "Native", "estimate", " native", "replayed "] {
            assert_eq!(F::parse(bad), None, "{bad:?}");
        }
    }

    #[test]
    fn a_fidelity_deserializes_from_its_name_and_from_nothing_else() {
        use super::Fidelity as F;
        for fidelity in F::ALL {
            let text = format!("\"{}\"", fidelity.name());
            assert_eq!(serde_json::from_str::<F>(&text).unwrap(), fidelity);
        }
        for bad in ["\"Native\"", "\"exact\"", "1", "null"] {
            assert!(serde_json::from_str::<F>(bad).is_err(), "{bad}");
        }
    }
}
