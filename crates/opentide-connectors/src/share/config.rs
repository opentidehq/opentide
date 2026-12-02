//! A sharing destination as the engine reads it: `sharing.toml`'s block with its
//! `api_key` resolved from the environment (`${NAME}` only: anything else is a
//! literal, reported by the command line and still used). The file's loading
//! and its findings are the command line's.

use opentide_schema::configuration::sharing::MispBlock;
use regex::Regex;
use std::sync::OnceLock;

/// The one sharing integration.
pub const INTEGRATION_MISP: &str = "misp";

/// One destination, its key resolved (`MispBlock`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Block {
    /// The block's name.
    pub name: String,
    /// The instance's URL.
    pub url: String,
    /// The highest TLP shared.
    pub max_tlp: String,
    /// The resolved secret; `None` when unset. Never printed.
    pub api_key: Option<String>,
    /// `enabled`.
    pub enabled: bool,
    /// `object_types`.
    pub object_types: Vec<String>,
    /// `rule_statuses`.
    pub rule_statuses: Vec<String>,
    /// `organisation_uuid`.
    pub organisation_uuid: Option<String>,
    /// `publish`.
    pub publish: bool,
    /// `verify_ssl`.
    pub verify_ssl: bool,
}

impl Block {
    /// The secret for the client, `None` when unset (`resolved_api_key`).
    pub fn resolved_api_key(&self) -> Option<&str> {
        self.api_key.as_deref().filter(|key| !key.is_empty())
    }

    /// A block from the merged model, its key resolved through `env` (the
    /// value of a variable, `None` when it is unset).
    pub fn resolve(block: MispBlock, env: impl Fn(&str) -> Option<String>) -> Self {
        let api_key = match block.api_key.as_deref() {
            None | Some("") => None,
            Some(written) => match api_key_pattern().captures(written) {
                // A `${NAME}` reference: the variable's value, unset when empty.
                Some(captures) => captures
                    .get(1)
                    .and_then(|name| env(name.as_str()))
                    .filter(|value| !value.is_empty()),
                // A literal (reported as `api_key_literal`) is the key.
                None => Some(written.to_owned()),
            },
        };
        Self {
            name: block.name,
            url: block.url,
            max_tlp: block.max_tlp,
            api_key,
            enabled: block.enabled,
            object_types: block.object_types,
            rule_statuses: block.rule_statuses,
            organisation_uuid: block.organisation_uuid,
            publish: block.publish,
            verify_ssl: block.verify_ssl,
        }
    }
}

#[expect(
    clippy::expect_used,
    reason = "a literal pattern, compiled once; it cannot fail"
)]
fn api_key_pattern() -> &'static Regex {
    static PATTERN: OnceLock<Regex> = OnceLock::new();
    PATTERN.get_or_init(|| Regex::new(r"^\$\{([A-Z][A-Z0-9_]*)\}$").expect("a valid pattern"))
}
