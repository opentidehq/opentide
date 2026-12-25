//! The fields a condition can be on, as far as opentide knows them: what a
//! language server offers ([`offered_fields`]) and what
//! `exclusion_field_unknown` warns about, a condition on a field that the
//! platform's catalogue does not have (exclusions 1.0, diagnostics). A tenant adds fields, so it is a warning, and nothing is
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
//! The columns `visibility.toml` declares are those of the merged
//! configuration, the parent's layer included. Where it declares nothing, the
//! datasets in use stay (a language server's host supplies them).
//!
//! What another finding refuses is not warned about again: an operator the
//! platform cannot write, a column the query removed, and a compiled query
//! the language check fails.
//!
//! Verus: out of scope (rule 3): looks names up in catalogues, tested per platform

use std::collections::{HashMap, HashSet};
use std::sync::{Arc, Mutex, PoisonError};

use indexmap::IndexMap;
use opentide_core::codes;
use opentide_core::datasets::{self, DeclaredDatasets};
use opentide_core::json::Json;
use opentide_kql::output::{Documented, documented_columns};
use opentide_kql::{Catalog, Dialect};
use opentide_schema::objects::platform::Exclusion;
use opentide_schema::objects::platform::exclusion::{Condition, is_field_name};
use opentide_schema::platforms::PlatformId;

use super::{Lands, Language, Target, lands, language_fault};

/// What one run has worked out already: many rules read the same table, and
/// the entries of `exclusions.toml` reach every one of them.
#[derive(Debug, Default)]
pub struct Memo {
    /// By query: the columns of a KQL query's rows.
    columns: Answers<Option<Arc<Documented>>>,
    /// By query and compiled query: whether another finding refuses a KQL
    /// condition.
    refused: Answers<bool>,
    /// By language and query: what the language says of unknown fields.
    hints: Answers<Arc<Vec<String>>>,
}

/// Answers under one set of declared datasets each. A key holds the set's
/// address, and its value the set itself, so no other set takes the address.
#[derive(Debug)]
struct Answers<T>(Mutex<HashMap<Key, (Arc<DeclaredDatasets>, T)>>);

/// The declared set, the platform or language, and two texts of the question.
type Key = (usize, String, String, String);

impl<T> Default for Answers<T> {
    fn default() -> Self {
        Self(Mutex::default())
    }
}

impl<T: Clone> Answers<T> {
    /// The answer for `of` under the datasets in use, asked once.
    fn get(&self, of: [&str; 3], ask: impl FnOnce() -> T) -> T {
        let declared = datasets::current();
        let [kind, first, second] = of.map(str::to_owned);
        let key = (Arc::as_ptr(&declared) as usize, kind, first, second);
        let lock = || self.0.lock().unwrap_or_else(PoisonError::into_inner);
        if let Some((_, answer)) = lock().get(&key) {
            return answer.clone();
        }
        // Asked outside the lock: the rules of a run are checked in parallel.
        let answer = ask();
        lock().insert(key, (declared, answer.clone()));
        answer
    }
}

/// The conditions of `entry` on a field the catalogue does not have, where
/// the filter lands in the query `base` of the block `block`: each by index,
/// with the sentence that follows the entry's name.
pub(crate) fn unknown_fields(
    target: &Target,
    block: &Json,
    base: &str,
    entry: &Exclusion,
    memo: &Memo,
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
            let compiled = || {
                let terms = std::slice::from_ref(&term);
                language.assemble(base, &IndexMap::new(), terms).done().0
            };
            // Whether the field is unknown first: what another finding
            // refuses takes dearer analyses, of the few that are.
            let why = match language {
                Language::ElasticFilters => not_ecs(block, condition)?,
                Language::Kql(platform) => not_a_column(memo, base, condition, platform)?,
                _ => new_hint(memo, language, base, &compiled())?,
            };
            let refused = |query: &str| {
                language.misplaced(base, &alone, &term).is_some()
                    || language_fault(language, base, query).is_some()
            };
            let refused = match language {
                Language::ElasticFilters => language.misplaced(base, &alone, &term).is_some(),
                Language::Kql(platform) => {
                    let query = compiled();
                    let of = [platform.as_str(), base, query.as_str()];
                    memo.refused.get(of, || refused(&query))
                }
                _ => refused(&compiled()),
            };
            (!refused).then_some((at, why))
        })
        .collect()
}

/// The columns `base` of a `platform` rule can filter on: those of the
/// built-in schema, which says whether the table is one opentide knows, and
/// those the workspace's log sources declare.
fn columns_of(base: &str, platform: PlatformId) -> Option<Arc<Documented>> {
    let dialect = Dialect::for_platform(platform.as_str());
    let mut built_in = documented_columns(base, Catalog::cached(dialect))?;
    let declared = documented_columns(base, &Catalog::for_workspace(dialect, base))?;
    built_in.columns.extend(declared.columns);
    Some(Arc::new(built_in))
}

/// The fields a condition of an entry of the `platform` block `block` can be
/// on where its filter lands, under the datasets in use: the columns of the
/// query's result where it lands on rows (KQL, and ES|QL), and the ECS fields
/// of a rule whose `filters` read ECS indices only. Only names the compiler
/// takes. `None` where they are not known, as `exclusion_field_unknown` says
/// nothing there.
pub fn offered_fields(platform: PlatformId, block: &Json) -> Option<Vec<String>> {
    let query = || block.get("query").and_then(Json::as_str);
    let found: Vec<String> = match (lands(platform, Some(block))?, platform) {
        (Lands::Rows, PlatformId::Sentinel | PlatformId::MicrosoftDefender) => {
            columns_of(query()?, platform)?.columns.clone()
        }
        (Lands::Rows, PlatformId::Elastic) => opentide_esql::output_columns(query()?)?,
        (Lands::Events, PlatformId::Elastic) => {
            let indices = ecs_indices(block)?;
            let declared = opentide_ecs::declared_fields(&indices);
            let ecs = opentide_ecs::fields()
                .iter()
                .map(|field| field.name.clone());
            ecs.chain(declared.into_keys()).collect()
        }
        _ => return None,
    };
    let mut seen = HashSet::new();
    let fields: Vec<String> = found
        .into_iter()
        .filter(|name| is_field_name(platform.as_str(), name) && seen.insert(name.clone()))
        .collect();
    (!fields.is_empty()).then_some(fields)
}

/// The indices of an Elastic rule, where each holds ECS documents.
fn ecs_indices(block: &Json) -> Option<Vec<&str>> {
    // A data view's indices are the tenant's to say.
    if block.get("data_view_id").is_some_and(|id| !id.is_null()) {
        return None;
    }
    let Some(Json::Array(index)) = block.get("index") else {
        return None;
    };
    let indices: Vec<&str> = index.iter().filter_map(Json::as_str).collect();
    opentide_ecs::indices_are_ecs(&indices).then_some(indices)
}

/// Why the field of `condition` is no column of the query's tables.
fn not_a_column(
    memo: &Memo,
    base: &str,
    condition: &Condition,
    platform: PlatformId,
) -> Option<String> {
    let written = condition.field.as_str();
    // `a.b` is the property `b` of the column `a`.
    let column = written.split('.').next().unwrap_or(written);
    // `_ResourceId` and its like are Log Analytics' own, `_CF` a column a
    // data collection rule adds: no table's reference lists them all.
    if column.starts_with('_') || column.ends_with("_CF") {
        return None;
    }
    // A custom detection takes `TimeGenerated` as well as the `Timestamp`
    // of Defender's schema.
    if platform == PlatformId::MicrosoftDefender && column.eq_ignore_ascii_case("TimeGenerated") {
        return None;
    }
    let found = memo
        .columns
        .get([platform.as_str(), base, ""], || columns_of(base, platform))?;
    let columns = || found.columns.iter();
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
        found.source
    ))
}

/// Why the field of `condition` looks like a misspelt ECS field, where the
/// rule reads ECS indices only.
fn not_ecs(block: &Json, condition: &Condition) -> Option<String> {
    let indices = ecs_indices(block)?;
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
fn new_hint(memo: &Memo, language: Language<'_>, base: &str, query: &str) -> Option<String> {
    let found = hints(language, query);
    if found.is_empty() {
        return None;
    }
    // S1QL reads a sub-query otherwise than a rule, and Lucene by dialect.
    let kind = format!("{language:?}");
    let of_base = memo
        .hints
        .get([&kind, base, ""], || Arc::new(hints(language, base)));
    let mut alone = of_base.to_vec();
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
