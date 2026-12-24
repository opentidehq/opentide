//! The environment a connector reads: a snapshot the caller hands over.
//!
//! Nothing here reads the process environment on its own: the CLI passes the
//! variables it was started with (its `Env`), and a test passes its own, so
//! two tenants in one run, or two runs in one process, never see each
//! other's proxies, CA bundles or credentials.

use std::collections::BTreeMap;

/// Environment variables, by name. Its `Debug` names the variables and never
/// prints a value: they hold credentials.
#[derive(Clone, Default, PartialEq, Eq)]
pub struct Environment {
    vars: BTreeMap<String, String>,
}

impl std::fmt::Debug for Environment {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Environment")
            .field("names", &self.vars.keys().collect::<Vec<_>>())
            .finish()
    }
}

impl Environment {
    /// An environment of these variables.
    pub fn from_pairs<K: Into<String>, V: Into<String>>(
        pairs: impl IntoIterator<Item = (K, V)>,
    ) -> Self {
        Self {
            vars: pairs
                .into_iter()
                .map(|(key, value)| (key.into(), value.into()))
                .collect(),
        }
    }

    /// The process's own environment (a binary's `main`; never a library's default).
    #[expect(
        clippy::disallowed_methods,
        reason = "the one place that reads it, for a binary's `main`"
    )]
    pub fn process() -> Self {
        Self::from_pairs(
            std::env::vars_os().filter_map(|(key, value)| {
                Some((key.into_string().ok()?, value.into_string().ok()?))
            }),
        )
    }

    /// A variable's value, as set; `None` when it is unset.
    pub fn raw(&self, name: &str) -> Option<&str> {
        self.vars.get(name).map(String::as_str)
    }

    /// A variable's value when it is set and not blank.
    pub fn get(&self, name: &str) -> Option<&str> {
        self.raw(name).filter(|value| !value.trim().is_empty())
    }

    /// The first of *names* that is set and not blank.
    pub fn first(&self, names: &[&str]) -> Option<&str> {
        names.iter().find_map(|name| self.get(name))
    }

    /// The same environment with *name* set to *value*.
    #[must_use]
    pub fn with(mut self, name: &str, value: &str) -> Self {
        self.vars.insert(name.to_owned(), value.to_owned());
        self
    }

    /// Every variable, in name order.
    pub fn iter(&self) -> impl Iterator<Item = (&str, &str)> {
        self.vars
            .iter()
            .map(|(key, value)| (key.as_str(), value.as_str()))
    }
}

#[cfg(test)]
mod tests {
    use super::Environment;

    #[test]
    fn debug_names_the_variables_and_never_a_value() {
        let environment =
            Environment::from_pairs([("S1_TOKEN", "s1-secret"), ("HOME", "/home/me")]);
        let shown = format!("{environment:?} {environment:#?}");
        assert!(
            shown.contains("S1_TOKEN") && shown.contains("HOME"),
            "{shown}"
        );
        assert!(
            !shown.contains("s1-secret") && !shown.contains("/home/me"),
            "{shown}"
        );
    }
}
