//! `sharing.toml`, loaded: the bundled file, the workspace's, then the parent
//! instance's, merged block by block by `opentide-schema`
//! ([`merge_sharing`]); each block's `api_key` resolved from the environment
//! (`${NAME}` only: anything else is a literal, reported and still used).

pub use opentide_connectors::share::config::{Block, INTEGRATION_MISP};
use opentide_schema::configuration::Severity;
use opentide_schema::configuration::checks::{bundled_status_names, status_names};
use opentide_schema::configuration::sharing::{SharingIssue, merge_sharing};
use opentide_schema::configuration::{bundled, toml};
use opentide_schema::tree::{Node, NodeRef};
use opentide_workspace::Workspace;

use crate::env::Env;
use crate::redact::{NOT_UTF8, toml_position};

/// The merged configuration and its findings (`SharingConfig`).
#[derive(Clone, Debug, Default)]
pub struct Sharing {
    /// The destinations; empty when a finding is an error.
    pub blocks: Vec<Block>,
    /// Every finding, structural ones first.
    pub issues: Vec<SharingIssue>,
}

impl Sharing {
    /// The findings whose severity is an error, in order.
    pub fn errors(&self) -> Vec<&SharingIssue> {
        self.issues
            .iter()
            .filter(|issue| issue.severity == Severity::Error)
            .collect()
    }

    /// The warnings' messages.
    pub fn warnings(&self) -> Vec<String> {
        self.issues
            .iter()
            .filter(|issue| issue.severity == Severity::Warning)
            .map(|issue| issue.message.clone())
            .collect()
    }

    /// Every resolved key, to redact from the output.
    pub fn secrets(&self) -> Vec<String> {
        self.blocks
            .iter()
            .filter_map(|block| block.api_key.clone())
            .filter(|key| !key.is_empty())
            .collect()
    }
}

fn structural(code: &'static str, message: String) -> SharingIssue {
    SharingIssue {
        code,
        message,
        severity: Severity::Error,
        block: None,
        integration: None,
        field_name: None,
        location: None,
        occurrences: Vec::new(),
    }
}

/// Loads the workspace's sharing configuration.
pub fn load(workspace: &Workspace, env: &Env) -> Sharing {
    let fs = workspace.fs().as_ref();
    let mut issues = Vec::new();
    let mut documents: Vec<NodeRef> = Vec::new();
    // The bundled folder holds no `sharing/` and its file always parses.
    if let Some(text) = bundled::text("sharing.toml")
        && let Ok(document) = toml::parse(text)
        && document
            .node()
            .entries()
            .is_some_and(|entries| !entries.is_empty())
    {
        documents.push(document);
    }
    for folder in &workspace.configuration().folders {
        let directory = folder.join("sharing");
        if fs.is_dir(&directory) {
            issues.push(structural(
                "sharing_directory",
                format!(
                    "{} is not a sharing configuration. Use a single sharing.toml file.",
                    directory.display()
                ),
            ));
        }
        let file = folder.join("sharing.toml");
        let problem = match fs.read_if_present(&file) {
            Ok(None) => continue,
            Err(error) => Some(format!("the file could not be read: {error}")),
            Ok(Some(bytes)) => match String::from_utf8(bytes) {
                Err(_) => Some(NOT_UTF8.to_owned()),
                Ok(text) => match toml::parse(&text) {
                    // Where, never what: a parser's message may quote the file.
                    Err(error) => Some(format!("not valid TOML: {}", toml_position(&error))),
                    Ok(document) => {
                        if document
                            .node()
                            .entries()
                            .is_some_and(|entries| !entries.is_empty())
                        {
                            documents.push(document);
                        }
                        None
                    }
                },
            },
        };
        if let Some(problem) = problem {
            issues.push(structural(
                "config_parse",
                format!("Could not read sharing.toml: {problem}"),
            ));
        }
    }
    let statuses = workspace
        .configuration()
        .resolved
        .get("deployment")
        .map(status_names)
        .unwrap_or_else(bundled_status_names);
    let layers: Vec<Node<'_>> = documents.iter().map(NodeRef::node).collect();
    let merged = merge_sharing(&layers, &statuses, &bundled::tlp_names());
    issues.extend(merged.issues);
    let failed = issues.iter().any(|issue| issue.severity == Severity::Error);
    let blocks = if failed {
        Vec::new()
    } else {
        merged
            .blocks
            .into_iter()
            .map(|block| Block::resolve(block, |name| env.get(name).map(str::to_owned)))
            .collect()
    };
    Sharing { blocks, issues }
}

#[cfg(test)]
mod tests {
    use opentide_schema::configuration::sharing::MispBlock;

    use super::*;

    fn lookup(env: &Env) -> impl Fn(&str) -> Option<String> + '_ {
        move |name| env.get(name).map(str::to_owned)
    }

    fn block(key: Option<&str>) -> MispBlock {
        MispBlock {
            name: "misp-prod".into(),
            url: "https://misp.example".into(),
            max_tlp: "amber".into(),
            api_key: key.map(str::to_owned),
            enabled: true,
            object_types: vec!["rule".into()],
            rule_statuses: vec!["PRODUCTION".into()],
            organisation_uuid: None,
            publish: false,
            verify_ssl: true,
        }
    }

    #[test]
    fn keys_resolve_from_the_environment_or_stay_literal() {
        let env = Env::from_pairs([("MISP_KEY", "s3cret"), ("EMPTY", "")]);
        let resolved = Block::resolve(block(Some("${MISP_KEY}")), lookup(&env));
        assert_eq!(resolved.resolved_api_key(), Some("s3cret"));
        assert_eq!(
            Block::resolve(block(Some("${EMPTY}")), lookup(&env)).api_key,
            None
        );
        assert_eq!(
            Block::resolve(block(Some("${UNSET}")), lookup(&env)).api_key,
            None
        );
        assert_eq!(
            Block::resolve(block(Some(" ${MISP_KEY}")), lookup(&env))
                .api_key
                .as_deref(),
            Some(" ${MISP_KEY}"),
            "whitespace makes a literal"
        );
        assert_eq!(
            Block::resolve(block(None), lookup(&env)).resolved_api_key(),
            None
        );
        let sharing = Sharing {
            blocks: vec![resolved],
            issues: Vec::new(),
        };
        assert_eq!(sharing.secrets(), ["s3cret"]);
        assert!(sharing.errors().is_empty());
    }

    /// A `sharing.toml` opentide cannot read says where, in the system's or
    /// the parser's own terms, and never quotes the file.
    #[test]
    fn an_unreadable_sharing_file_is_named_without_python_class_names() {
        let repo = tempfile::tempdir().unwrap();
        let folder = repo.path().join(".opentide/configurations");
        std::fs::create_dir_all(&folder).unwrap();
        let message = |bytes: &[u8]| {
            std::fs::write(folder.join("sharing.toml"), bytes).unwrap();
            let workspace = Workspace::open_os(Some(repo.path().to_path_buf())).unwrap();
            let sharing = load(&workspace, &Env::from_pairs([("HOME", "/nonexistent")]));
            let errors = sharing.errors();
            assert_eq!(errors.len(), 1, "{:?}", sharing.issues);
            assert_eq!(errors[0].code, "config_parse");
            errors[0].message.clone()
        };
        assert_eq!(
            message(b"[[blocks]]\nsecret: \"hunter2\"\n"),
            "Could not read sharing.toml: not valid TOML: line 2, column 9"
        );
        assert_eq!(
            message(b"\xff\xfe[x]\n"),
            "Could not read sharing.toml: the file is not valid UTF-8"
        );
    }

    #[test]
    fn a_sharing_folder_is_refused_in_favour_of_the_file() {
        let repo = tempfile::tempdir().unwrap();
        let folder = repo.path().join(".opentide/configurations");
        std::fs::create_dir_all(folder.join("sharing")).unwrap();
        let workspace = Workspace::open_os(Some(repo.path().to_path_buf())).unwrap();
        let sharing = load(&workspace, &Env::from_pairs([("HOME", "/nonexistent")]));
        let errors: Vec<(&str, &str)> = sharing
            .errors()
            .iter()
            .map(|issue| (issue.code, issue.message.as_str()))
            .collect();
        let [("sharing_directory", message)] = errors.as_slice() else {
            panic!("{errors:?}");
        };
        let named = message
            .strip_suffix(" is not a sharing configuration. Use a single sharing.toml file.")
            .unwrap_or_else(|| panic!("{message}"));
        let folder = workspace.root().join(".opentide/configurations/sharing");
        // Compared as paths: Windows writes the separators its own way.
        assert_eq!(std::path::Path::new(named), folder);
        assert!(sharing.blocks.is_empty());
    }
}
