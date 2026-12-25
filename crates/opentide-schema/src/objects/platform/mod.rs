//! The rule platform blocks (UC-1.4, #810): `configurations.<platform>`,
//! schemas `platform::<platform>::1.0`.
//!
//! Each block is one struct: the fields every block shares first
//! (`platform_block!`), then the block's own. A field's doc comment is its
//! schema description.
//!
//! | Check | Here |
//! |-------|------|
//! | `schema` is the block's registered identifier (after the fields) | [`check_platform_schema`] |
//! | a query is not blank (after) | [`check_query_text`], [`query_text`] |
//! | Elastic's block shape (before the fields) | [`elastic::block_codes`], the named check `elastic_rule_shape` |
//! | Sysdig's block shape (before) | [`sysdig::block_codes`], the named check `sysdig_rule_shape` |
//! | HarfangLab's block shape (before) | [`harfanglab::yara::block_codes`], the named check `harfanglab_rule_shape` |
//! | Graylog's constraints (before) | [`graylog::findings`], the named check `graylog_constraints`: one [`ErrorKind::Constraint`](crate::error::ErrorKind::Constraint) per finding |
//! | a Sentinel technique and duration (after) | [`sentinel::check_technique`], [`sentinel::check_duration`] |
//! | Sysdig's `minimum_engine_version` (at least 0, an integer) | [`sysdig::minimum_engine_version`] |
//! | keys a block accepts outside its schema | [`LEGACY_KEYS`] (none: every list is empty) |
//! | the block models, by platform | [`PLATFORM_CONFIG_MODELS`], closed |
//! | the keys and shared properties editor schemas add | [`schema`] |
//! | `tide.meta.deprecation` (`deprecated_field`) | [`deprecation`] |
//!
//! The named checks are Rust functions registered by name ([`NAMED_CHECKS`]);
//! each one's message is `<Model> validation failed with code(s): …`
//! ([`codes_message`]), the codes sorted and joined with `, `.

pub mod bitdefender;
pub mod carbon_black;
pub mod crowdstrike;
pub mod datadog;
pub mod deprecation;
pub mod microsoft_defender;
pub mod rapid7;
/// Elastic Security durations: `opentide_core::duration`, the grammar the
/// language server's advisories share.
pub use opentide_core::duration as durations;
pub mod elastic;
pub mod exabeam;
pub mod exclusion;
pub mod falco_text;
pub mod google_secops;
pub mod graylog;
pub mod harfanglab;
pub mod schema;
pub mod sentinel;
pub mod sentinel_one;
pub mod splunk;
pub mod sysdig;

#[cfg(test)]
mod table;
#[cfg(test)]
mod tests;
pub(crate) mod window;

use std::collections::BTreeSet;

use crate::SchemaError;
use crate::configuration::repr;
use crate::from_node::{Context, FromNode};
use crate::objects::checks::Violation;
use crate::platforms::PlatformId;
use crate::tree::{Builder, Node, NodeRef, Scalar, Value};
use vstd::prelude::*;

pub use bitdefender::BitdefenderConfig;
pub use carbon_black::CarbonBlackConfig;
pub use crowdstrike::CrowdstrikeConfig;
pub use datadog::DatadogConfig;
pub use elastic::ElasticConfig;
pub use exabeam::ExabeamConfig;
pub use exclusion::Exclusion;
pub use google_secops::GoogleSecopsConfig;
pub use google_secops::advisories::Advisory;
pub use graylog::GraylogConfig;
pub use harfanglab::HarfangLabConfig;
pub use microsoft_defender::MicrosoftDefenderConfig;
pub use rapid7::Rapid7Config;
pub use sentinel::SentinelConfig;
pub use sentinel_one::SentinelOneConfig;
pub use splunk::SplunkConfig;
pub use sysdig::SysdigConfig;

/// Declares a platform block: the shared fields of `PlatformConfigBase`
/// (`enabled`, `name`, `schema`, `status`, `flags`, `tenants`,
/// `contributors`, `exclusions`), in its order, then the block's own. `$identifier` is the
/// block's registered schema (`platform::sentinel::1.0`); the module declares
/// `fn platform_schema_field`, the field's conversion, with
/// [`platform_schema_field!`].
macro_rules! platform_block {
    (
        $(#[$meta:meta])*
        pub struct $name:ident [$identifier:literal $(, $earlier:literal)*] {
            $($body:tt)*
        }
    ) => {
        $(#[$meta])*
        pub struct $name {
            /// Whether this platform block is active.
            #[serde(default)]
            pub enabled: bool,
            /// Platform-specific rule name.
            #[serde(default)]
            pub name: String,
            /// Platform schema identifier, for example `platform::sentinel::1.0`.
            #[serde(
                rename = "schema",
                alias = "platform_schema",
                default,
                skip_serializing_if = "Option::is_none"
            )]
            #[schemars(extend("tide.template.required" = true))]
            #[from_node(with = "platform_schema_field")]
            #[garde(custom($crate::objects::platform::garde_platform_schema(
                $identifier,
                &[$($earlier),*],
            )))]
            pub platform_schema: Option<String>,
            /// Deployment status of this platform block, from the statuses in `deployment.toml`. Required:
            /// the deploy planner selects on it.
            pub status: String,
            /// Platform flags.
            #[serde(default, skip_serializing_if = "Option::is_none")]
            pub flags: Option<Vec<String>>,
            /// Target tenant identifiers.
            #[serde(default, skip_serializing_if = "Option::is_none")]
            pub tenants: Option<Vec<String>>,
            /// Platform contributors.
            #[serde(default, skip_serializing_if = "Option::is_none")]
            pub contributors: Option<Vec<String>>,
            /// Matches this block's query leaves out, per tenant and until a date.
            #[serde(default, skip_serializing_if = "Option::is_none")]
            #[from_node(with = "exclusions_field")]
            pub exclusions: Option<Vec<crate::objects::platform::Exclusion>>,
            $($body)*
        }

        impl $crate::objects::platform::PlatformBlock for $name {
            const SCHEMA_IDENTIFIER: &'static str = $identifier;
            const EARLIER_IDENTIFIERS: &'static [&'static str] = &[$($earlier),*];

            fn status(&self) -> &str {
                &self.status
            }

            fn enabled(&self) -> bool {
                self.enabled
            }

            fn tenants(&self) -> Option<&[String]> {
                self.tenants.as_deref()
            }
        }

        /// `exclusions`, read for this block's platform.
        fn exclusions_field(
            node: $crate::tree::Node<'_>,
            cx: &mut $crate::from_node::Context,
        ) -> Option<Option<Vec<$crate::objects::platform::Exclusion>>> {
            let platform = <$name as $crate::objects::platform::PlatformBlock>::platform();
            $crate::objects::platform::exclusion::from_block(node, cx, platform)
        }

        /// `schema`: the block's registered identifier, an earlier one it
        /// still reads, or left out.
        fn platform_schema_field(
            node: $crate::tree::Node<'_>,
            cx: &mut $crate::from_node::Context,
        ) -> Option<Option<String>> {
            $crate::objects::platform::platform_schema(node, cx, $identifier, &[$($earlier),*])
        }
    };
}

pub(crate) use platform_block;

/// Declares a unit enum of literal values (`Literal["a", "b"]`), each
/// `Variant = "value"`, with the schema `{"type": "string", "enum": [...]}`,
/// or `const` for a single value.
macro_rules! literal_enum {
    ($(#[$meta:meta])* $name:ident { $($variant:ident = $value:literal,)* }) => {
        $(#[$meta])*
        #[derive(
            Debug, Clone, Copy, PartialEq, Eq, ::serde::Serialize, ::serde::Deserialize,
            $crate::FromNode,
        )]
        #[from_node(literal)]
        pub enum $name {
            $(
                #[doc = concat!("`", $value, "`.")]
                #[serde(rename = $value)]
                $variant,
            )*
        }

        impl ::schemars::JsonSchema for $name {
            fn schema_name() -> ::std::borrow::Cow<'static, str> {
                stringify!($name).into()
            }

            // A `Literal` is written in place, never under `$defs`; the
            // templates offer its first value only so (generate::template).
            fn inline_schema() -> bool {
                true
            }

            fn json_schema(_: &mut ::schemars::SchemaGenerator) -> ::schemars::Schema {
                $crate::objects::platform::literal_schema(&[$($value),*])
            }
        }
    };
}

pub(crate) use literal_enum;

/// The schema of a string `Literal`: `const` for one value, else
/// `enum`.
pub(crate) fn literal_schema(values: &[&str]) -> schemars::Schema {
    match values {
        [one] => schemars::json_schema!({"type": "string", "const": one}),
        _ => schemars::json_schema!({"type": "string", "enum": values}),
    }
}

/// The schema of an optional `Literal` (`Literal[...] | None`): `anyOf` the
/// literal and `null`. Without it, schemars folds the null into the inlined
/// literal's `enum` (`[..., null]`), which no published schema has.
pub(crate) fn optional_literal<T: schemars::JsonSchema>(
    generator: &mut schemars::SchemaGenerator,
) -> schemars::Schema {
    let literal = generator.subschema_for::<T>();
    schemars::json_schema!({"anyOf": [literal, {"type": "null"}]})
}

/// The schema of a `float`: a number, without schemars' `format`.
pub(crate) fn number_schema(_: &mut schemars::SchemaGenerator) -> schemars::Schema {
    schemars::json_schema!({"type": "number"})
}

/// The schema of `list[Any] | None`.
pub(crate) fn optional_any_list(_: &mut schemars::SchemaGenerator) -> schemars::Schema {
    schemars::json_schema!({"anyOf": [{"type": "array", "items": {}}, {"type": "null"}]})
}

/// What every platform block has (`PlatformConfigBase`).
pub trait PlatformBlock {
    /// The block's registered schema identifier: its newest revision.
    const SCHEMA_IDENTIFIER: &'static str;

    /// The earlier revisions a block may still declare, oldest first: such a
    /// block is read under this revision's model and rules
    /// (`platform::sysdig::1.0` under sysdig-1.1). Most platforms have none.
    const EARLIER_IDENTIFIERS: &'static [&'static str] = &[];

    /// `status`: the deployment status the planner selects on.
    fn status(&self) -> &str;

    /// `enabled`.
    fn enabled(&self) -> bool;

    /// `tenants`, when set.
    fn tenants(&self) -> Option<&[String]>;

    /// The platform's key in `configurations` (`sentinel`): the identifier's
    /// middle part.
    fn platform() -> &'static str {
        Self::SCHEMA_IDENTIFIER
            .split("::")
            .nth(1)
            .unwrap_or(Self::SCHEMA_IDENTIFIER)
    }
}

/// One entry of the closed registry: the key under `configurations`, the
/// model's class name, and its schema identifier.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Registered {
    /// The key under `configurations` (`sentinel`).
    pub key: &'static str,
    /// The model's name in messages (`SentinelConfig`).
    pub model: &'static str,
    /// The block's schema identifier (`platform::sentinel::1.0`): its newest
    /// revision.
    pub schema: &'static str,
    /// The earlier revisions a block may still declare, read under
    /// [`schema`](Self::schema)'s model, oldest first.
    pub earlier: &'static [&'static str],
}

/// `PLATFORM_CONFIG_MODELS`: the blocks, in the container's order. It is
/// closed: a key not listed is not a platform (`RuleConfigurations` refuses it
/// as an extra key).
pub const PLATFORM_CONFIG_MODELS: [Registered; crate::platforms::COUNT] = [
    registered::<SentinelConfig>(PlatformId::Sentinel, "SentinelConfig"),
    registered::<MicrosoftDefenderConfig>(PlatformId::MicrosoftDefender, "MicrosoftDefenderConfig"),
    registered::<SplunkConfig>(PlatformId::Splunk, "SplunkConfig"),
    registered::<SentinelOneConfig>(PlatformId::SentinelOne, "SentinelOneConfig"),
    registered::<CrowdstrikeConfig>(PlatformId::Crowdstrike, "CrowdstrikeConfig"),
    registered::<HarfangLabConfig>(PlatformId::Harfanglab, "HarfangLabConfig"),
    registered::<CarbonBlackConfig>(PlatformId::CarbonBlackCloud, "CarbonBlackConfig"),
    registered::<ElasticConfig>(PlatformId::Elastic, "ElasticConfig"),
    registered::<SysdigConfig>(PlatformId::Sysdig, "SysdigConfig"),
    registered::<BitdefenderConfig>(PlatformId::Bitdefender, "BitdefenderConfig"),
    registered::<GraylogConfig>(PlatformId::Graylog, "GraylogConfig"),
    registered::<ExabeamConfig>(PlatformId::Exabeam, "ExabeamConfig"),
    registered::<GoogleSecopsConfig>(PlatformId::GoogleSecops, "GoogleSecopsConfig"),
    registered::<DatadogConfig>(PlatformId::Datadog, "DatadogConfig"),
    registered::<Rapid7Config>(PlatformId::Rapid7, "Rapid7Config"),
];

const fn registered<T: PlatformBlock>(platform: PlatformId, model: &'static str) -> Registered {
    Registered {
        key: platform.as_str(),
        model,
        schema: T::SCHEMA_IDENTIFIER,
        earlier: T::EARLIER_IDENTIFIERS,
    }
}

/// The registry entry for a `configurations` key.
pub fn registered_model(key: &str) -> Option<&'static Registered> {
    PLATFORM_CONFIG_MODELS.iter().find(|entry| entry.key == key)
}

/// One model's legacy keys: each spelling and the field it fills, or `None`
/// when the key is dropped.
pub type LegacyKeys = &'static [(&'static str, Option<&'static str>)];

/// The keys a model's before-validator accepts although its schema does not
/// list them, by model name: each a legacy spelling,
/// relative to the model, and the field it fills, or `None` when the key is
/// dropped. The language server's catalog reads them. Every list here is
/// empty: the before-validators report constraint codes and accept no extra
/// key. So no block tolerates a key, and the pre-pass
/// ([`fill_legacy_keys`]) has nothing to move.
pub const LEGACY_KEYS: &[(&str, LegacyKeys)] = &[
    ("ElasticConfig", &[]),
    ("SysdigConfig", &[]),
    ("BitdefenderConfig", &[]),
    ("ExabeamConfig", &[]),
    ("GoogleSecopsConfig", &[]),
    ("DatadogConfig", &[]),
    ("Rapid7Config", &[]),
];

/// The legacy keys of `model` ([`LEGACY_KEYS`]); a model that declares none
/// has none.
pub fn legacy_keys(model: &str) -> LegacyKeys {
    LEGACY_KEYS
        .iter()
        .find(|(name, _)| *name == model)
        .map_or(&[], |(_, keys)| *keys)
}

/// The legacy-keys pre-pass: a block with each of `model`'s legacy
/// top-level keys moved to the field it fills, unless that field is set
/// (`None` drops the key). The keys are tolerated by the model, so the
/// conversion reports nothing about them; with no key declared
/// ([`LEGACY_KEYS`]) the block is returned as it is.
pub fn fill_legacy_keys(model: &str, block: Node<'_>) -> NodeRef {
    let keys = legacy_keys(model);
    let Value::Map(entries) = block.value() else {
        return block.to_ref();
    };
    if keys.is_empty() {
        return block.to_ref();
    }
    let mut builder = Builder::new();
    builder.at(block.start()).map();
    for entry in entries {
        let key = entry.key.as_str();
        match keys.iter().find(|(legacy, _)| Some(*legacy) == key) {
            None => {
                builder.graft(entry.key).graft(entry.value);
            }
            Some((_, None)) => {}
            Some((_, Some(target))) => {
                let taken = entries
                    .iter()
                    .any(|other| other.key.as_str() == Some(target));
                if !taken {
                    builder
                        .scalar_between(
                            Scalar::Str(target),
                            entry.key.start(),
                            entry.key.end(),
                            None,
                        )
                        .graft(entry.value);
                }
            }
        }
    }
    builder.at(block.end()).end();
    // Keys and values alternate in one mapping, so the builder makes a tree.
    builder.finish().unwrap_or_else(|_| block.to_ref())
}

/// `is_legacy_external_id_key`: a vendor id key a block carried before
/// deployment state moved to `.opentide/states/deployment/` (RFC 0010):
/// `rule_id`, `rule_id_bundle` or `rule_id::<tenant>`. A block's model
/// refuses it as an extra key; `validate` reports `external_id_in_rule`
/// instead ([`is_superseded`]).
pub fn is_legacy_external_id_key(key: &str) -> bool {
    matches!(key, "rule_id" | "rule_id_bundle") || key.starts_with("rule_id::")
}

/// `is_superseded_extra_key`: a schema error at
/// `configurations.<platform>.<legacy id key>`, which `validate` leaves out
/// because `external_id_in_rule` reports the key, or at
/// `configurations.carbon_black_cloud.report`, which
/// `carbon_black_report_removed` reports ([`carbon_black::is_removed_report`]).
pub fn is_superseded(field_path: &[String]) -> bool {
    (field_path.len() == 3
        && field_path[0] == "configurations"
        && is_legacy_external_id_key(&field_path[2]))
        || carbon_black::is_removed_report(field_path)
}

/// One finding of a named check that places each code: the code, its path
/// relative to the block, and what is wrong.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Finding {
    /// The constraint code (`graylog_schedule`).
    pub code: &'static str,
    /// The keys from the block to the value the finding is about.
    pub path: Vec<String>,
    /// The message.
    pub message: String,
}

/// A named check: a Rust function registered by name, run on a block's raw
/// node before its fields, giving the block's constraint codes.
#[derive(Debug, Clone, Copy)]
pub struct NamedCheck {
    /// The check's name (`elastic_rule_shape`).
    pub name: &'static str,
    /// The model it runs on.
    pub model: &'static str,
    /// The codes it finds on a block (sorted), empty when it passes.
    pub run: fn(Node<'_>) -> BTreeSet<&'static str>,
    /// For a check that places each code (graylog-1.0 and the platforms after
    /// it): its findings, each reported as its own error typed by its code at
    /// its path. `None` reports the codes as one `invalid_value` on the block.
    pub findings: Option<fn(Node<'_>) -> Vec<Finding>>,
}

/// The named checks, by name: `elastic_rule_shape` (rule types, removed flat
/// keys, and every other constraint of `ElasticConfig`'s before-validator)
/// and `sysdig_rule_shape` (a condition or `append_to_rule`, and every other
/// constraint of `SysdigConfig`'s), and `bitdefender_rule_shape` (the
/// bitdefender-1.0 constraint codes, which `BitdefenderConfig` reports one
/// per finding at its path, [`bitdefender::block_findings`]), and
/// `graylog_constraints` (every `graylog_*` constraint code, each at its key), and
/// `harfanglab_rule_shape` (harfanglab-1.0 1.2's one kind per block and the
/// YARA forms' codes, [`harfanglab::yara::block_codes`]).
pub const NAMED_CHECKS: [NamedCheck; 5] = [
    NamedCheck {
        name: "elastic_rule_shape",
        model: "ElasticConfig",
        run: elastic::block_codes,
        findings: None,
    },
    NamedCheck {
        name: "sysdig_rule_shape",
        model: "SysdigConfig",
        run: sysdig::block_codes,
        findings: None,
    },
    NamedCheck {
        name: "graylog_constraints",
        model: "GraylogConfig",
        run: graylog::block_codes,
        findings: Some(graylog::findings),
    },
    NamedCheck {
        name: "bitdefender_rule_shape",
        model: "BitdefenderConfig",
        run: bitdefender::block_codes,
        // Its model reports each finding at its path itself
        // (`bitdefender::block_findings`).
        findings: None,
    },
    NamedCheck {
        name: "harfanglab_rule_shape",
        model: "HarfangLabConfig",
        run: harfanglab::yara::block_codes,
        findings: None,
    },
];

/// Every code a platform block's model reports as an error typed by its own
/// code ([`ErrorKind::Constraint`](crate::error::ErrorKind::Constraint)),
/// read from each platform's own list: Bitdefender's
/// ([`bitdefender::checks::CODE_MESSAGES`]), Graylog's
/// ([`graylog::constraint_codes`]), Exabeam's ([`exabeam::constraint_codes`]),
/// Microsoft Defender's ([`microsoft_defender::CONSTRAINT_CODES`]), Microsoft Sentinel's ([`sentinel::CONSTRAINT_CODES`]), HarfangLab's Sigma groups ([`harfanglab::CONSTRAINT_CODES`]) and Google
/// SecOps' ([`google_secops::CONSTRAINT_CODES`], but `unknown_key`, which
/// its model reports as an unknown key), then Datadog's
/// ([`datadog::constraint_codes`]), and the rule's `response`'s
/// ([`super::response::CONSTRAINT_CODES`]). `validate` attributes a finding
/// under one of them to its `schema` check, which runs the models. The other
/// platforms' named checks report their codes in one `schema_validation`
/// finding ([`codes_message`]).
pub fn constraint_codes() -> impl Iterator<Item = &'static str> {
    bitdefender::checks::CODE_MESSAGES
        .iter()
        .map(|(code, _)| *code)
        .chain(graylog::constraint_codes())
        .chain(exabeam::constraint_codes())
        .chain(datadog::constraint_codes())
        .chain(rapid7::constraint_codes())
        .chain(microsoft_defender::CONSTRAINT_CODES)
        .chain([exclusion::INVALID, opentide_core::codes::EXCLUSION_FIELD])
        .chain(sentinel::CONSTRAINT_CODES)
        .chain(splunk::CONSTRAINT_CODES)
        .chain(sysdig::CONSTRAINT_CODES)
        .chain(harfanglab::CONSTRAINT_CODES)
        .chain(crate::objects::objective::CONSTRAINT_CODES)
        .chain(crate::objects::response::CONSTRAINT_CODES)
        .chain(
            google_secops::CONSTRAINT_CODES
                .into_iter()
                .filter(|code| *code != "unknown_key"),
        )
}

/// Every block advisory a rule earns, each platform's in the platform
/// table's order: a warning that never rejects the rule, which `validate`
/// and `lint`'s `queries` check report at its field path. Bitdefender's
/// ([`bitdefender::advisories::advisories`]), Graylog's
/// ([`graylog::advisories`], which read the workspace's Graylog tenants:
/// `graylog_tenants`), Exabeam's ([`exabeam::advisories`]), then Google
/// SecOps' ([`google_secops::advisories::advisories`]), then Datadog's
/// ([`datadog::advisories`]), then HarfangLab's ([`harfanglab::advisories`]), then
/// Splunk's ([`splunk::advisories`]), as lint orders them.
pub fn block_advisories(
    rule: Node<'_>,
    graylog_tenants: &[graylog::TenantView<'_>],
) -> Vec<Advisory> {
    let convert = |code, field_path, message| Advisory {
        code,
        field_path,
        message,
    };
    let mut found: Vec<Advisory> = bitdefender::advisories::advisories(rule)
        .into_iter()
        .map(|advisory| convert(advisory.code, advisory.field_path, advisory.message))
        .collect();
    found.extend(
        graylog::advisories(rule, graylog_tenants)
            .into_iter()
            .map(|advisory| convert(advisory.code, advisory.field_path, advisory.message)),
    );
    found.extend(exabeam::advisories(rule));
    found.extend(microsoft_defender::advisories(rule));
    found.extend(google_secops::advisories::advisories(rule));
    found.extend(datadog::advisories(rule));
    found.extend(rapid7::advisories(rule));
    found.extend(harfanglab::advisories(rule));
    found.extend(splunk::advisories(rule));
    found
}

/// The node a platform block's `yara.signature` names when it is written as
/// a YAML alias (`yara_signature_alias`): its anchor's, where the finding is
/// placed. HarfangLab's own check
/// ([`harfanglab::yara::aliased_signature`]), or the yara-1.0 one every other
/// platform with a `YaraSignature` takes ([`bitdefender::checks::signature_aliases`]).
#[must_use]
pub fn aliased_yara_signature<'n>(rule: Node<'n>, platform: &str) -> Option<Node<'n>> {
    if platform == PlatformId::Harfanglab.as_str() {
        return harfanglab::yara::aliased_signature(rule);
    }
    bitdefender::checks::signature_aliases(rule)
        .into_iter()
        .find(|(aliased, _)| *aliased == platform)
        .map(|(_, node)| node)
}

/// The named check called `name`.
pub fn named_check(name: &str) -> Option<&'static NamedCheck> {
    NAMED_CHECKS.iter().find(|check| check.name == name)
}

/// The message for a before-validator's codes: `<Model> validation failed
/// with code(s): a, b`.
pub fn codes_message(model: &str, codes: &BTreeSet<&str>) -> String {
    let joined: Vec<&str> = codes.iter().copied().collect();
    format!(
        "{model} validation failed with code(s): {}",
        joined.join(", ")
    )
}

/// Runs the named check of `model` on a block's raw node as a `mode="before"`
/// model validator: a block without `status` is left to the field (a missing
/// status is "missing required field", as on the other platforms); codes found are one
/// `invalid_value` on the block, and the block's fields are not converted.
pub(crate) fn before(model: &'static str, node: Node<'_>, cx: &mut Context) -> bool {
    let Some(check) = NAMED_CHECKS.iter().find(|check| check.model == model) else {
        return true;
    };
    if let Some(findings) = check.findings {
        let findings = findings(node);
        for finding in &findings {
            report_finding(finding, node, cx);
        }
        return findings.is_empty();
    }
    let codes = (check.run)(node);
    if codes.is_empty() {
        return true;
    }
    let mut message = codes_message(model, &codes);
    // Elastic's codes that name a field: the message says which values are
    // at fault and what to do (B3: "code(s): duration" with no hint of
    // `14d`; E2E-3: "code(s): language" with no reason). A block whose only
    // fault is one duration is placed at it.
    if model == "ElasticConfig" {
        let mut details = Vec::new();
        let mut placed = None;
        if codes.contains("duration") {
            let bad = elastic::bad_durations(node);
            let lone = bad.len() == 1 && codes.len() == 1;
            // Placed at its value, the finding's path names the field already.
            details.push(elastic::duration_detail(node, !lone));
            if lone && let [(path, value)] = bad.as_slice() {
                placed = Some((*path, *value));
            }
        }
        if codes.contains("language") {
            details.push(elastic::language_detail(node));
        }
        if codes.contains("esql_source") {
            details.push(elastic::esql_source_detail(node));
        }
        if !details.is_empty() {
            message = format!("{message} ({})", details.join("; "));
        }
        if let Some((path, value)) = placed {
            let keys: Vec<&str> = path.split('.').collect();
            report_at(
                &keys,
                &Violation::value_error(message).with_codes(codes.iter().copied()),
                value,
                cx,
            );
            return false;
        }
    }
    Violation::value_error(message)
        .with_codes(codes.iter().copied())
        .report(node, cx);
    false
}

/// `violation` on `node`, at `keys` below the current path.
fn report_at(keys: &[&str], violation: &Violation, node: Node<'_>, cx: &mut Context) {
    match keys.split_first() {
        None => violation.report(node, cx),
        Some((key, rest)) => cx.at_key(key, |cx| report_at(rest, violation, node, cx)),
    }
}

/// One finding as an error typed by its code, at its path under the block.
/// Its node (its input and span) is the block, wherever the path points.
fn report_finding(finding: &Finding, block: Node<'_>, cx: &mut Context) {
    fn at(path: &[String], finding: &Finding, block: Node<'_>, cx: &mut Context) {
        match path.split_first() {
            None => cx.error(
                crate::error::ErrorKind::Constraint(finding.code),
                finding.message.clone(),
                block,
            ),
            Some((key, rest)) => cx.at_key(key, |cx| at(rest, finding, block, cx)),
        }
    }
    at(&finding.path, finding, block, cx);
}

/// garde: a named check on a block built in memory, through its serialised
/// form (the same function the conversion runs).
pub(crate) fn garde_named<T: serde::Serialize>(model: &'static str, block: &T) -> garde::Result {
    let Some(check) = NAMED_CHECKS.iter().find(|check| check.model == model) else {
        return Ok(());
    };
    let value = serde_json::to_value(block)
        .map_err(|error| garde::Error::new(format!("{model} does not serialise: {error}")))?;
    let tree = json_node(&value);
    let node = tree.node();
    if let Some(findings) = check.findings {
        let findings = findings(node);
        return match findings.first() {
            None => Ok(()),
            Some(first) => Err(garde::Error::new(format!(
                "{}: {}: {}",
                first.code,
                first.path.join("."),
                first.message
            ))),
        };
    }
    let codes = (check.run)(node);
    if codes.is_empty() {
        Ok(())
    } else {
        Err(garde::Error::new(codes_message(model, &codes)))
    }
}

/// A JSON value as a node without positions.
pub(crate) fn json_node(value: &serde_json::Value) -> NodeRef {
    let mut builder = Builder::new();
    build_json(&mut builder, value);
    // One value, collections closed and keys strings: the builder makes a tree.
    builder
        .finish()
        .unwrap_or_else(|_| NodeRef::null_at(crate::node::Mark::default()))
}

fn build_json(builder: &mut Builder, value: &serde_json::Value) {
    use serde_json::Value as Json;
    match value {
        Json::Null => {
            builder.scalar(Scalar::Null);
        }
        Json::Bool(flag) => {
            builder.scalar(Scalar::Bool(*flag));
        }
        Json::Number(number) => {
            builder.scalar(match number.as_i64() {
                Some(integer) => Scalar::Int(integer),
                None => Scalar::Float(number.as_f64().unwrap_or(f64::NAN)),
            });
        }
        Json::String(text) => {
            builder.scalar(Scalar::Str(text));
        }
        Json::Array(items) => {
            builder.seq();
            for item in items {
                build_json(builder, item);
            }
            builder.end();
        }
        Json::Object(map) => {
            builder.map();
            for (key, item) in map {
                builder.scalar(Scalar::Str(key));
                build_json(builder, item);
            }
            builder.end();
        }
    }
}

/// `QueryText`: a query must not be blank. Every deployer treats a falsy query
/// as "nothing to deploy" and moves on, so `query: ""` is the same silent skip
/// as no query at all.
pub fn check_query_text(value: &str) -> Result<(), Violation> {
    if value.trim().is_empty() {
        Err(Violation::value_error("query must not be empty"))
    } else {
        Ok(())
    }
}

/// `QueryText` in the conversion: a string, not blank.
pub fn query_text(node: Node<'_>, cx: &mut Context) -> Option<String> {
    let value = String::from_node(node, cx)?;
    match check_query_text(&value) {
        Ok(()) => Some(value),
        Err(violation) => {
            violation.report(node, cx);
            None
        }
    }
}

/// `QueryText | None`.
pub fn optional_query_text(node: Node<'_>, cx: &mut Context) -> Option<Option<String>> {
    if matches!(node.value(), Value::Null) {
        return Some(None);
    }
    query_text(node, cx).map(Some)
}

/// garde: [`check_query_text`].
pub fn garde_query_text(value: &str, _pins: &crate::Pins) -> garde::Result {
    check_query_text(value).map_err(Violation::into_garde)
}

/// garde: [`check_query_text`] on a present value.
pub fn garde_optional_query_text(value: &Option<String>, pins: &crate::Pins) -> garde::Result {
    value
        .as_deref()
        .map_or(Ok(()), |value| garde_query_text(value, pins))
}

/// The severities a block's own `severity` takes where deploy maps it
/// (CrowdStrike's `details.severity`, Microsoft Defender's
/// `alert.severity`): the `alert_severity` vocabulary's names, in this case.
/// The compilers map these five and refuse anything else, so a value outside
/// them passed `validate` and failed the deploy with "Invalid Severity"
/// (#1751).
pub const SEVERITIES: [&str; 5] = ["Informational", "Low", "Medium", "High", "Critical"];

/// A block's `severity` is one of [`SEVERITIES`], exactly; an empty string
/// is unset, as deploy reads it (the rule's `response.alert_severity`
/// then). The message names the five, and the one meant when only the case
/// is wrong.
pub fn check_severity(value: &str) -> Result<(), Violation> {
    if value.is_empty() || SEVERITIES.contains(&value) {
        return Ok(());
    }
    let expected = format!(
        "{} or {}",
        SEVERITIES[..SEVERITIES.len() - 1].join(", "),
        SEVERITIES[SEVERITIES.len() - 1]
    );
    let meant = SEVERITIES
        .iter()
        .find(|severity| severity.eq_ignore_ascii_case(value))
        .map(|severity| format!("; did you mean {}?", repr::quote(severity)))
        .unwrap_or_default();
    let mut violation = Violation::value_error(format!(
        "deploy takes {expected} (exact case), not {}{meant}",
        repr::quote(value)
    ));
    violation.context.push(("expected", expected));
    Err(violation)
}

/// A block's optional `severity` in the conversion: `null`, or a string
/// [`check_severity`] accepts.
pub fn optional_severity(node: Node<'_>, cx: &mut Context) -> Option<Option<String>> {
    if matches!(node.value(), Value::Null) {
        return Some(None);
    }
    let value = String::from_node(node, cx)?;
    match check_severity(&value) {
        Ok(()) => Some(Some(value)),
        Err(violation) => {
            violation.report(node, cx);
            None
        }
    }
}

/// garde: [`check_severity`] on a present value.
pub fn garde_optional_severity(value: &Option<String>, _pins: &crate::Pins) -> garde::Result {
    value.as_deref().map_or(Ok(()), |value| {
        check_severity(value).map_err(Violation::into_garde)
    })
}

/// `schema` names the block's registered revision, one of the *earlier*
/// revisions it still reads under the registered one's rules, or is left out.
/// Nothing reads the identifier at deploy, so an unregistered one
/// (`splunk::2.1`, another platform's) validated and said nothing true about
/// the block.
pub fn check_platform_schema(
    value: &str,
    expected: &str,
    earlier: &[&str],
) -> Result<(), Violation> {
    if value == expected || earlier.contains(&value) {
        return Ok(());
    }
    let mut known: Vec<String> = earlier.iter().map(|id| repr::quote(id)).collect();
    known.push(repr::quote(expected));
    Err(Violation::value_error(format!(
        "unknown platform schema {}: this block's schema is {}",
        repr::quote(value),
        known.join(" or ")
    )))
}

/// `schema` in the conversion: `null`, or a string naming `expected`.
pub fn platform_schema(
    node: Node<'_>,
    cx: &mut Context,
    expected: &str,
    earlier: &[&str],
) -> Option<Option<String>> {
    if matches!(node.value(), Value::Null) {
        return Some(None);
    }
    let value = String::from_node(node, cx)?;
    match check_platform_schema(&value, expected, earlier) {
        Ok(()) => Some(Some(value)),
        Err(violation) => {
            violation.report(node, cx);
            None
        }
    }
}

/// garde: [`check_platform_schema`] for a block whose identifier is
/// `expected`, which still reads the *earlier* revisions.
pub fn garde_platform_schema(
    expected: &'static str,
    earlier: &'static [&'static str],
) -> impl FnOnce(&Option<String>, &crate::Pins) -> garde::Result {
    move |value, _pins| match value {
        None => Ok(()),
        Some(value) => {
            check_platform_schema(value, expected, earlier).map_err(Violation::into_garde)
        }
    }
}

/// A block of any platform, read on its own.
#[derive(Debug, Clone, PartialEq, serde::Serialize)]
// `allow`, not `expect`: on wasm32 (32-bit pointers) the variants are within
// the lint's limit, so an expectation would be unfulfilled there.
#[allow(
    clippy::large_enum_variant,
    reason = "one value per block read, matched at once; boxing would only add a step"
)]
#[serde(untagged)]
pub enum PlatformConfig {
    /// `sentinel`.
    Sentinel(SentinelConfig),
    /// `microsoft_defender`.
    MicrosoftDefender(MicrosoftDefenderConfig),
    /// `splunk`.
    Splunk(SplunkConfig),
    /// `sentinel_one`.
    SentinelOne(SentinelOneConfig),
    /// `crowdstrike`.
    Crowdstrike(CrowdstrikeConfig),
    /// `harfanglab`.
    HarfangLab(HarfangLabConfig),
    /// `carbon_black_cloud`.
    CarbonBlack(CarbonBlackConfig),
    /// `elastic`.
    Elastic(ElasticConfig),
    /// `sysdig`.
    Sysdig(SysdigConfig),
    /// `bitdefender`.
    Bitdefender(BitdefenderConfig),
    /// `exabeam`.
    Exabeam(ExabeamConfig),
    /// `google_secops`.
    GoogleSecops(GoogleSecopsConfig),
    /// `graylog`.
    Graylog(GraylogConfig),
    /// `datadog`.
    Datadog(DatadogConfig),
    /// `rapid7`.
    Rapid7(Rapid7Config),
}

/// Why [`parse_platform_config`] refused a block.
#[derive(Debug, Clone, PartialEq)]
pub enum ParseError {
    /// The key is not in [`PLATFORM_CONFIG_MODELS`] (`Unknown platform 'x'`).
    UnknownPlatform(String),
    /// The block's errors, at paths relative to the block.
    Invalid(Vec<SchemaError>),
}

/// `parse_platform_config`: a block of `platform`, read by its model, with the
/// errors placed relative to the block.
pub fn parse_platform_config(platform: &str, node: Node<'_>) -> Result<PlatformConfig, ParseError> {
    fn read<T: FromNode>(
        node: Node<'_>,
        wrap: fn(T) -> PlatformConfig,
    ) -> Result<PlatformConfig, ParseError> {
        let mut cx = Context::new();
        let value = T::from_node(node, &mut cx);
        let errors = cx.into_errors();
        match value {
            Some(value) if errors.is_empty() => Ok(wrap(value)),
            _ => Err(ParseError::Invalid(errors)),
        }
    }
    let Some(platform) = PlatformId::parse(platform) else {
        return Err(ParseError::UnknownPlatform(format!(
            "Unknown platform {}",
            repr::quote(platform)
        )));
    };
    match platform {
        PlatformId::Sentinel => read(node, PlatformConfig::Sentinel),
        PlatformId::MicrosoftDefender => read(node, PlatformConfig::MicrosoftDefender),
        PlatformId::Splunk => read(node, PlatformConfig::Splunk),
        PlatformId::SentinelOne => read(node, PlatformConfig::SentinelOne),
        PlatformId::Crowdstrike => read(node, PlatformConfig::Crowdstrike),
        PlatformId::Harfanglab => read(node, PlatformConfig::HarfangLab),
        PlatformId::CarbonBlackCloud => read(node, PlatformConfig::CarbonBlack),
        PlatformId::Elastic => read(node, PlatformConfig::Elastic),
        PlatformId::Sysdig => read(node, PlatformConfig::Sysdig),
        PlatformId::Bitdefender => read(node, PlatformConfig::Bitdefender),
        PlatformId::Exabeam => read(node, PlatformConfig::Exabeam),
        PlatformId::GoogleSecops => read(node, PlatformConfig::GoogleSecops),
        PlatformId::Graylog => read(node, PlatformConfig::Graylog),
        PlatformId::Datadog => read(node, PlatformConfig::Datadog),
        PlatformId::Rapid7 => read(node, PlatformConfig::Rapid7),
    }
}

/// Whether a block's tree, aliases counted at each use, has at most
/// [`crate::from_node::BUDGET`] nodes. A named check judges only such a
/// block: a larger one (a tree of aliases) is left to the conversion, whose
/// budget stops it with its `Limit` error, so no check walks a tree that
/// costs more than reading it may. The walk is [`walk_within`]'s: it returns
/// after at most `BUDGET + 1` nodes, whatever the tree of aliases.
pub(crate) fn within_budget(node: Node<'_>) -> bool {
    walk_within(node, crate::from_node::BUDGET)
}

/// A node's children are its items, or its entries' keys and values.
impl Children for Node<'_> {
    fn push_children(&self, stack: &mut Vec<Self>) {
        match self.value() {
            Value::Seq(items) => stack.extend(items.iter()),
            Value::Map(entries) => {
                for entry in entries {
                    stack.push(entry.key);
                    stack.push(entry.value);
                }
            }
            _ => {}
        }
    }
}

/// Whether the tree under `root` has at most `budget` nodes, each node
/// counted at each use, and the nodes the walk took off its stack (ghost).
///
/// Proved with Verus (#2625): the walk returns after at most `budget + 1`
/// pops, whatever the tree (`decreases remaining`), and `true` only after at
/// most `budget`.
#[verus_spec(r =>
    with
        -> r_ghost: Ghost<nat>
    ensures
        r_ghost@ <= budget + 1,
        r ==> r_ghost@ <= budget,
)]
pub fn walk_within<N: Children>(root: N, budget: usize) -> bool {
    let mut remaining = budget;
    let mut stack = Vec::new();
    stack.push(root);
    let mut within = false;
    proof_decl! { let ghost mut pops: nat = 0; }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant_except_break
            pops + remaining == budget,
            !within,
        ensures
            pops <= budget + 1,
            within ==> pops <= budget,
        decreases remaining,
    ))]
    loop {
        let Some(node) = stack.pop() else {
            within = true;
            break;
        };
        proof! {
            pops = pops + 1;
        }
        if remaining == 0 {
            break;
        }
        remaining -= 1;
        node.push_children(&mut stack);
    }
    proof_with! { |= Ghost(pops) }
    within
}

// The contract: what the code above is proved against. Ghost only, erased from a normal build.
verus! {

/// A node of a tree a walk reads, a shared subtree (an alias) counted at
/// each use.
pub trait Children: Sized {
    /// Pushes the node's children onto `stack`. Nothing is assumed of what
    /// it pushes: the walk's bound holds whatever the tree is.
    fn push_children(&self, stack: &mut Vec<Self>);
}

} // verus!

/// Whether a key holds a value: it is set (not null) and is not an empty
/// string, sequence or mapping. A boolean or a number is a value, `false`
/// and `0` included.
pub(crate) fn filled(node: Option<Node<'_>>) -> bool {
    match node.map(Node::value) {
        None | Some(Value::Null) => false,
        Some(Value::Str(text) | Value::Datetime(text)) => !text.is_empty(),
        Some(Value::Seq(items)) => !items.is_empty(),
        Some(Value::Map(entries)) => !entries.is_empty(),
        Some(Value::Bool(_) | Value::Int(_) | Value::Float(_)) => true,
    }
}

/// The node's text when it is a non-empty string.
pub(crate) fn non_empty_str(node: Option<Node<'_>>) -> Option<&str> {
    node.and_then(|node| node.as_str())
        .filter(|text| !text.is_empty())
}

/// `raw.get(key) is not None`.
pub(crate) fn present(node: Option<Node<'_>>) -> bool {
    !matches!(node.map(Node::value), None | Some(Value::Null))
}

/// A mapping's value at `key`, when the node is a mapping.
pub(crate) fn get<'n>(node: Option<Node<'n>>, key: &str) -> Option<Node<'n>> {
    node.and_then(|node| node.get(key))
}

/// A mapping's value at `name`, a null left out: a key whose value is null is
/// the key not written.
pub(crate) fn field<'n>(node: Node<'n>, name: &str) -> Option<Node<'n>> {
    node.get(name)
        .filter(|value| !matches!(value.value(), Value::Null))
}

/// The mapping's keys whose values are set.
pub(crate) fn keys(node: Node<'_>) -> Vec<&str> {
    match node.value() {
        Value::Map(entries) => entries
            .iter()
            .filter(|entry| !matches!(entry.value.value(), Value::Null))
            .filter_map(|entry| entry.key.as_str())
            .collect(),
        _ => Vec::new(),
    }
}

/// The node's text when it is a string, empty or not.
pub(crate) fn text(node: Option<Node<'_>>) -> Option<&str> {
    match node.map(Node::value) {
        Some(Value::Str(text)) => Some(text),
        _ => None,
    }
}

/// The items of a sequence; none for any other node.
pub(crate) fn items(node: Option<Node<'_>>) -> crate::tree::Items<'_> {
    node.and_then(Node::items).unwrap_or_default()
}

/// Whether the node is a mapping.
pub(crate) fn is_map(node: Option<Node<'_>>) -> bool {
    matches!(node.map(Node::value), Some(Value::Map(_)))
}
