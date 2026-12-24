//! What the exclusions hygiene job decides (exclusions 1.0, "The hygiene
//! job"): whether what the record holds for a rule on a tenant is what a
//! deploy would compile today, and which entries are expired, expire soon or
//! run longer than `max_lifetime`.
//!
//! Verus: out of scope (rule 3): compares two short lists by name and sorts entries by date

use std::collections::BTreeMap;

use jiff::civil::Date;
use opentide_schema::configuration::exclusions::Settings;
use opentide_schema::migration::expired::expired;
use opentide_schema::objects::platform::exclusion;
use opentide_workspace::state::exclusions::{Applied, Source};

use super::Compiled;

/// What a deploy that compiled `compiled` writes into the record.
pub fn applied(compiled: Vec<Compiled>) -> Vec<Applied> {
    compiled
        .into_iter()
        .map(|entry| Applied {
            digest: digest(&entry.content),
            expires: entry.expires,
            name: entry.name,
            source: if entry.workspace {
                Source::Workspace
            } else {
                Source::Rule
            },
        })
        .collect()
}

/// The record's digest of an entry whose compiled text is `content`
/// ([`Compiled::content`]).
pub fn digest(content: &str) -> String {
    format!(
        "sha256:{}",
        opentide_core::text::sha256_hex(content.as_bytes())
    )
}

/// How the record and today's entries differ for one name.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Change {
    /// Recorded, and past the `expires` it was recorded with.
    Expired,
    /// Recorded, and no longer applicable for another reason: deleted,
    /// disabled or out of the tenant's reach.
    Removed,
    /// Applicable, and not recorded.
    Added,
    /// Both, with another digest.
    Changed,
}

impl Change {
    /// As the report writes it.
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Expired => "expired",
            Self::Removed => "removed",
            Self::Added => "added",
            Self::Changed => "changed",
        }
    }
}

/// The names on which `recorded` and `now` differ on `today`, in name order:
/// none for a (rule, platform, tenant) that is not stale. A new `expires`,
/// `reason` or `owner` compiles the same text, so it is no difference.
pub fn differences(recorded: &[Applied], now: &[Applied], today: Date) -> Vec<(String, Change)> {
    let mut found = BTreeMap::new();
    for held in recorded {
        let change = match now.iter().find(|entry| entry.name == held.name) {
            Some(entry) if entry.digest == held.digest => continue,
            Some(_) => Change::Changed,
            None if held
                .expires
                .as_deref()
                .is_some_and(|expires| expired(expires, today)) =>
            {
                Change::Expired
            }
            None => Change::Removed,
        };
        found.insert(held.name.clone(), change);
    }
    for entry in now {
        if !recorded.iter().any(|held| held.name == entry.name) {
            found.insert(entry.name.clone(), Change::Added);
        }
    }
    found.into_iter().collect()
}

/// One written entry, as the report lists it.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct Entry {
    /// Its owner.
    pub owner: String,
    /// Its last day; `None` for a rule exclusion without one.
    pub expires: Option<String>,
    /// Its name.
    pub name: String,
    /// The rule it is written in, by uuid; `None` for an entry of
    /// `exclusions.toml`.
    pub rule: Option<String>,
    /// The platform of the block it is in; `None` for an entry of
    /// `exclusions.toml`.
    pub platform: Option<String>,
}

/// The entries the report warns about, each list by owner, then by last day.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct Warned {
    /// Past `expires`.
    pub expired: Vec<Entry>,
    /// Within `warn_before` of `expires`, its last day included.
    pub expiring: Vec<Entry>,
    /// Further away than `max_lifetime` allows today.
    pub over_lifetime: Vec<Entry>,
}

/// The whole days from `today` to `expires`.
pub fn days_left(expires: &str, today: Date) -> Option<i32> {
    let expires = exclusion::date(expires)?;
    today
        .until((jiff::Unit::Day, expires))
        .ok()
        .map(|span| span.get_days())
}

/// `entries` sorted into what the report warns about on `today`.
pub fn warned(entries: Vec<Entry>, today: Date, settings: Settings) -> Warned {
    let mut found = Warned::default();
    let mut entries = entries;
    entries.sort();
    for entry in entries {
        let Some(days) = entry
            .expires
            .as_deref()
            .and_then(|expires| days_left(expires, today))
        else {
            continue;
        };
        if days < 0 {
            found.expired.push(entry);
        } else if days <= settings.warn_before_days {
            found.expiring.push(entry);
        } else if days > settings.max_lifetime_days {
            found.over_lifetime.push(entry);
        }
    }
    found
}

#[cfg(test)]
mod tests;
