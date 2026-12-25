//! `exclusion_field_unknown`: a condition on a field that the platform's
//! catalogue does not have, where opentide has one (exclusions 1.0,
//! diagnostics). A tenant adds fields, so it is a warning, and nothing is
//! said where the catalogue cannot tell:
//!
//! - Sentinel and Defender: the columns of the query's tables, with the ones
//!   the query and `visibility.toml` add. A table opentide has no schema for,
//!   and whatever loses the columns, says nothing.
//! - Elastic rules with `filters`: a near miss of an ECS field, where every
//!   index of the rule holds ECS documents. ECS allows custom fields.
//! - The other languages: what their own check says of an unknown field on
//!   the query with the condition, and not on the query alone.
//!
//! What another finding refuses is not warned about again: an operator the
//! platform cannot write, a column the query removed, and a compiled query
//! the language check fails.
//!
//! Verus: out of scope (rule 3): looks names up in catalogues, tested per platform

use indexmap::IndexMap;
use opentide_core::codes;
use opentide_core::json::Json;
use opentide_kql::{Catalog, Dialect, output::documented_columns};
use opentide_schema::objects::platform::Exclusion;
use opentide_schema::objects::platform::exclusion::Condition;
use opentide_schema::platforms::PlatformId;

use super::{Language, Target, language_fault};

/// The conditions of `entry` on a field the catalogue does not have, where
/// the filter lands in the query `base` of the block `block`: each by index,
/// with the sentence that follows the entry's name.
pub(crate) fn unknown_fields(
    target: &Target,
    block: &Json,
    base: &str,
    entry: &Exclusion,
) -> Vec<(usize, String)> {
    let Some(language) = Language::of(target) else {
        return Vec::new();
    };
    let conditions = entry.r#match.iter().flatten().enumerate();
    conditions
        .filter_map(|(at, condition)| {
            let alone = Exclusion {
                r#match: Some(vec![condition.clone()]),
                ..entry.clone()
            };
            let term = language.term(&alone).ok().flatten()?;
            if language.misplaced(base, &alone, &term).is_some() {
                return None;
            }
            if let Language::ElasticFilters = language {
                return Some((at, not_ecs(block, condition)?));
            }
            let (query, _) = language
                .assemble(base, &IndexMap::new(), std::slice::from_ref(&term))
                .done();
            if language_fault(language, base, &query).is_some() {
                return None;
            }
            let why = match language {
                Language::Kql(platform) => not_a_column(base, condition, platform),
                _ => new_hint(language, base, &query),
            };
            Some((at, why?))
        })
        .collect()
}

/// Why the field of `condition` is no column of the query's tables.
fn not_a_column(base: &str, condition: &Condition, platform: PlatformId) -> Option<String> {
    let written = condition.field.as_str();
    // `a.b` is the property `b` of the column `a`.
    let column = written.split('.').next().unwrap_or(written);
    // `_ResourceId` and its like are Log Analytics' own, `_CF` a column a
    // data collection rule adds: no table's reference lists them all.
    if column.starts_with('_') || column.ends_with("_CF") {
        return None;
    }
    let dialect = Dialect::for_platform(platform.as_str());
    // The built-in schema says whether the table is one opentide knows, the
    // workspace's adds the columns its log sources declare.
    let built_in = documented_columns(base, Catalog::cached(dialect))?;
    let declared = documented_columns(base, &Catalog::for_workspace(dialect, base))?;
    let columns = || built_in.columns.iter().chain(&declared.columns);
    // A column in another case is the near miss of the language check, or a
    // name the reference spells otherwise than the service.
    if columns().any(|name| name.eq_ignore_ascii_case(column)) {
        return None;
    }
    let near = opentide_core::suggest::closest(column, columns().map(String::as_str))
        .map_or_else(String::new, |near| format!("; did you mean `{near}`?"));
    let product = if platform == PlatformId::Sentinel {
        "Microsoft Sentinel"
    } else {
        "Microsoft Defender"
    };
    Some(format!(
        "`{column}` is not a column of {} in opentide's {product} schema, nor one the query \
         adds{near} (a tenant's table may hold it; if it does not, KQL fails the whole query)",
        built_in.source
    ))
}

/// Why the field of `condition` looks like a misspelt ECS field, where the
/// rule reads ECS indices only.
fn not_ecs(block: &Json, condition: &Condition) -> Option<String> {
    // A data view's indices are the tenant's to say.
    if block.get("data_view_id").is_some_and(|id| !id.is_null()) {
        return None;
    }
    let Some(Json::Array(index)) = block.get("index") else {
        return None;
    };
    let indices: Vec<&str> = index.iter().filter_map(Json::as_str).collect();
    if !opentide_ecs::indices_are_ecs(&indices) {
        return None;
    }
    let field = condition.field.as_str();
    let near = opentide_ecs::with_declared_fields(&indices, || opentide_ecs::unknown_field(field))?;
    Some(format!(
        "`{field}` is not an ECS {} field; did you mean `{near}`? (ECS allows custom fields, \
         so this is a warning)",
        opentide_ecs::version()
    ))
}

/// The first thing the language says of an unknown field in `query` and not
/// in `base`.
fn new_hint(language: Language<'_>, base: &str, query: &str) -> Option<String> {
    let found = hints(language, query);
    if found.is_empty() {
        return None;
    }
    let mut alone = hints(language, base);
    found.into_iter().find(|message| {
        let known = alone.iter().position(|other| other == message);
        known.map(|at| alone.swap_remove(at)).is_none()
    })
}

/// What the language check says of fields its catalogue does not have.
fn hints(language: Language<'_>, query: &str) -> Vec<String> {
    let found = match language {
        Language::Spl => opentide_spl::analyze(query).diagnostics,
        Language::Lucene(platform) => {
            let dialect = opentide_lucene::Dialect::for_platform(platform.as_str());
            opentide_lucene::analyze_with(query, dialect).diagnostics
        }
        Language::Esql => opentide_esql::analyze(query).diagnostics,
        Language::Exabeam => {
            let context = opentide_exabeam::Context::RULE;
            opentide_exabeam::analyze_with(query, &context).diagnostics
        }
        Language::Cql => {
            let profile = opentide_cql::Profile::CORRELATION_RULE;
            opentide_cql::analyze_with(query, &profile).diagnostics
        }
        Language::S1ql(context) => opentide_s1ql::analyze_with(query, &context).diagnostics,
        Language::Sigma => {
            opentide_sigma::analyze(query, opentide_sigma::Dialect::HarfangLab).diagnostics
        }
        // KQL reads a schema, above. YARA-L, Falco and Elastic's filters
        // refuse an unknown field or have no query text, and Datadog's
        // attributes are the tenant's own.
        Language::Kql(_)
        | Language::Datadog
        | Language::Yaral
        | Language::ElasticFilters
        | Language::Falco(_) => Vec::new(),
    };
    let unknown = [
        codes::SPL_UNKNOWN_DATAMODEL_FIELD,
        codes::CBC_UNKNOWN_FIELD,
        codes::GRAYLOG_SCHEMA_FIELD,
        codes::ECS_UNKNOWN_FIELD,
        codes::EXABEAM_UNKNOWN_FIELD,
        codes::CQL_UNKNOWN_FIELD,
        codes::S1QL_FIELD_NEAR_MISS,
        codes::SIGMA_UNKNOWN_FIELD,
    ];
    found
        .into_iter()
        .filter(|diagnostic| unknown.contains(&diagnostic.code.as_str()))
        // A hint of the language is a warning here.
        .map(|diagnostic| {
            diagnostic
                .message
                .replace("so this is a hint", "so this is a warning")
        })
        .collect()
}
