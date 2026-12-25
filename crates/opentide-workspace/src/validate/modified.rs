//! The blocks a deploy sends once the platform's `[[modifiers]]` apply: each
//! rule's block as each tenant receives it, read again through the rule's
//! model, so a modifier that makes a rule invalid on a tenant is found before
//! a deploy sends it (#2672). A modifier's own faults are the configuration
//! check's (`modifier_invalid`); this check reads the modifiers that load.
//!
//! What a modifier writes is checked against its field when the
//! configuration loads. What is left is what only the rule and the modifier
//! together make: a `prefix` that turns a valid value invalid, a `fill`
//! beside a field the rule sets, an `unset` the rest of the block needs.

use std::collections::{BTreeMap, BTreeSet};

use opentide_core::json::{Json, Object};
use opentide_schema::configuration::modifiers::{self, Modifier, Scope};
use opentide_schema::node::load;
use opentide_schema::platforms::PlatformId;
use opentide_schema::revisions::dispatch;
use opentide_schema::tree::{Node, Value};
use opentide_schema::vocab::quote;

use super::objects::Subject;
use crate::diagnostic::Diagnostic;

/// The code of a rule's block that a modifier makes invalid on a tenant.
pub const CODE: &str = "modifier_invalid_block";

/// An enabled platform's modifiers that load, and the tenants they may
/// apply on.
#[derive(Debug, Clone)]
pub struct PlatformModifiers {
    platform: String,
    modifiers: Vec<Modifier>,
    /// Each tenant's name, and whether it is `manual`: it takes only the
    /// rules whose block names it.
    tenants: Vec<(String, bool)>,
}

/// The modifiers of each platform in `enabled`, as the merged `platforms`
/// configuration holds them; `statuses` are `deployment.toml`'s.
pub fn configured(
    platforms: Option<Node<'_>>,
    enabled: &BTreeSet<String>,
    statuses: &[String],
) -> Vec<PlatformModifiers> {
    let Some(platforms) = platforms else {
        return Vec::new();
    };
    enabled
        .iter()
        .filter_map(|platform| {
            let config = platforms.get(platform)?;
            let listed = config.get("modifiers")?;
            let tenants: Vec<(String, bool)> = config
                .get("tenants")
                .and_then(Node::items)
                .map(|tenants| {
                    tenants
                        .iter()
                        .filter_map(|tenant| {
                            let name = tenant.get("name")?.as_str()?.to_owned();
                            let manual = tenant
                                .get("manual")
                                .is_some_and(|manual| manual.value() == Value::Bool(true));
                            Some((name, manual))
                        })
                        .collect()
                })
                .unwrap_or_default();
            let names: Vec<String> = tenants.iter().map(|(name, _)| name.clone()).collect();
            let (modifiers, _) = modifiers::read(
                &Json::from_node(listed),
                Scope {
                    platform: PlatformId::parse(platform),
                    statuses: (!statuses.is_empty()).then_some(statuses),
                    tenants: Some(&names),
                },
            );
            (!modifiers.is_empty()).then(|| PlatformModifiers {
                platform: platform.clone(),
                modifiers,
                tenants,
            })
        })
        .collect()
}

/// The errors the model reads in `rule`, by field path and message; `None`
/// when the rule cannot be read at all.
type Errors = BTreeSet<(Vec<String>, String)>;

fn model_errors(rule: &Json) -> Option<Errors> {
    // The rule as the model reads it from text: what was read from YAML
    // and what is checked again went through the same reading, so a
    // difference is the modifiers', never the round trip's.
    let document = load(&rule.to_compact()).ok()?;
    let read = dispatch::read(&document, "rule").ok()?;
    Some(match read.result {
        Ok(_) => Errors::new(),
        Err(errors) => errors
            .into_iter()
            .map(|error| (error.field_path(), error.message))
            .collect(),
    })
}

/// The strings of the list `key` of `block`.
fn strings(block: &Object, key: &str) -> Vec<String> {
    match block.get(key) {
        Some(Json::Array(items)) => items
            .iter()
            .filter_map(|item| item.as_str().map(str::to_owned))
            .collect(),
        _ => Vec::new(),
    }
}

/// `rule` with its `platform` block replaced by `block`.
fn with_block(rule: &Json, platform: &str, block: Object) -> Json {
    let mut rule = rule.clone();
    if let Json::Object(root) = &mut rule
        && let Some(Json::Object(configurations)) = root.get_mut("configurations")
    {
        configurations.insert(platform.to_owned(), Json::Object(block));
    }
    rule
}

/// How a finding names a group of tenants and the modifiers sent to them.
fn named(platform: &PlatformModifiers, held: &[usize], tenants: &[&str]) -> String {
    let tenants: Vec<String> = tenants.iter().map(|tenant| quote(tenant)).collect();
    let modifiers: Vec<String> = held
        .iter()
        .map(|&at| {
            platform.modifiers[at]
                .name
                .as_deref()
                .map_or_else(|| format!("#{}", at + 1), quote)
        })
        .collect();
    format!(
        "on {} {}, after {} {}",
        if tenants.len() == 1 {
            "tenant"
        } else {
            "tenants"
        },
        tenants.join(", "),
        if modifiers.len() == 1 {
            "modifier"
        } else {
            "modifiers"
        },
        modifiers.join(", ")
    )
}

/// The finding of each entry the block takes as written, and no more as
/// `tenants` receive it (`sent`), after the modifiers `held`: a modifier can
/// change the form a rule's exclusions are held to (`exclusion_adds_alerts`),
/// and what its platform can compile (a Falco rule's `source`).
fn adds_alerts(
    (subject, root): (&Subject<'_>, Node<'_>),
    platform: &PlatformModifiers,
    blocks: (&Object, &Object),
    (held, tenants): (&[usize], &[&str]),
    exclusions: &super::exclusions::Context,
) -> Vec<Diagnostic> {
    let found = super::exclusions::modified_adds_alerts(
        root,
        subject.uuid,
        &platform.platform,
        blocks,
        tenants,
        exclusions,
    );
    let diagnostic = |unsent: super::exclusions::Unsent| {
        let refused: Vec<&str> = unsent.tenants.iter().map(String::as_str).collect();
        let named = named(platform, held, &refused);
        let (file, field) = match unsent.file {
            Some(file) => (file, unsent.path),
            None => {
                let mut field = vec!["configurations".to_owned(), platform.platform.clone()];
                field.extend(unsent.path);
                (subject.path.to_path_buf(), field)
            }
        };
        Diagnostic::error(unsent.code, format!("{} ({named})", unsent.message))
            .object(subject.uuid, subject.family)
            .file(file)
            .at(field)
    };
    found.into_iter().map(diagnostic).collect()
}

/// The tenants of `platform` that receive `block` modified, grouped by the
/// modifiers they receive: those that receive one set receive one block.
fn receivers<'p>(
    platform: &'p PlatformModifiers,
    block: &Object,
) -> BTreeMap<Vec<usize>, Vec<&'p str>> {
    let status = block
        .get("status")
        .and_then(Json::as_str)
        .unwrap_or_default();
    let flags = strings(block, "flags");
    let listed = strings(block, "tenants");
    let mut groups: BTreeMap<Vec<usize>, Vec<&str>> = BTreeMap::new();
    for (tenant, manual) in &platform.tenants {
        if *manual && !listed.contains(tenant) {
            continue;
        }
        let held: Vec<usize> = platform
            .modifiers
            .iter()
            .enumerate()
            .filter(|(_, modifier)| modifier.guard.holds(status, tenant, &flags))
            .map(|(at, _)| at)
            .collect();
        if !held.is_empty() {
            groups.entry(held).or_default().push(tenant);
        }
    }
    groups
}

/// `block` as the modifiers `held` of `platform` leave it, and the paths they
/// could not apply to.
fn received(
    platform: &PlatformModifiers,
    block: &Object,
    held: &[usize],
) -> (Object, Vec<Vec<String>>) {
    let mut sent = block.clone();
    let mut refused = Vec::new();
    for &modifier in held {
        refused.extend(modifiers::apply(
            &mut sent,
            &platform.modifiers[modifier].edits,
        ));
    }
    (sent, refused)
}

/// The findings [`issues`] puts on an entry of `exclusions.toml` for one rule:
/// what an editor shows on that file.
pub(super) fn file_adds_alerts(
    subject: &Subject<'_>,
    root: Node<'_>,
    platforms: &[PlatformModifiers],
    exclusions: &super::exclusions::Context,
) -> Vec<Diagnostic> {
    let Some(configurations) = root.get("configurations") else {
        return Vec::new();
    };
    let mut found = Vec::new();
    for platform in platforms {
        let Some(Json::Object(block)) = configurations.get(&platform.platform).map(Json::from_node)
        else {
            continue;
        };
        for (held, tenants) in receivers(platform, &block) {
            let (sent, _) = received(platform, &block, &held);
            found.extend(adds_alerts(
                (subject, root),
                platform,
                (&block, &sent),
                (&held, &tenants),
                exclusions,
            ));
        }
    }
    found.retain(|finding| finding.file_path.as_deref() != Some(subject.path));
    found
}

/// The findings on rule `subject`, whose document's root is `root`: each
/// error the model reads in a block as a tenant receives it that it does not
/// read in the block as written.
pub fn issues(
    subject: &Subject<'_>,
    root: Node<'_>,
    platforms: &[PlatformModifiers],
    exclusions: &super::exclusions::Context,
) -> Vec<Diagnostic> {
    let Some(configurations) = root.get("configurations") else {
        return Vec::new();
    };
    let rule = Json::from_node(root);
    let mut baseline: Option<Option<Errors>> = None;
    let mut found = Vec::new();
    for platform in platforms {
        let Some(Json::Object(block)) = configurations.get(&platform.platform).map(Json::from_node)
        else {
            continue;
        };
        for (held, tenants) in receivers(platform, &block) {
            let at = |path: &[String]| {
                let mut field = vec!["configurations".to_owned(), platform.platform.clone()];
                field.extend(path.iter().cloned());
                field
            };
            let (sent, refused) = received(platform, &block, &held);
            for path in refused {
                found.push(
                    Diagnostic::error(
                        CODE,
                        format!(
                            "{} holds something other than text, so a prefix or suffix cannot \
                             apply ({})",
                            modifiers::display_path(&path),
                            named(platform, &held, &tenants)
                        ),
                    )
                    .object(subject.uuid, subject.family)
                    .file(subject.path)
                    .at(at(&path)),
                );
            }
            found.extend(adds_alerts(
                (subject, root),
                platform,
                (&block, &sent),
                (&held, &tenants),
                exclusions,
            ));
            let Some(after) = model_errors(&with_block(&rule, &platform.platform, sent)) else {
                continue;
            };
            let Some(before) = baseline.get_or_insert_with(|| model_errors(&rule)) else {
                continue;
            };
            let prefix = at(&[]);
            for (field_path, message) in after {
                if !field_path.starts_with(&prefix)
                    || before.contains(&(field_path.clone(), message.clone()))
                {
                    continue;
                }
                found.push(
                    Diagnostic::error(
                        CODE,
                        format!("{message} ({})", named(platform, &held, &tenants)),
                    )
                    .object(subject.uuid, subject.family)
                    .file(subject.path)
                    .at(field_path),
                );
            }
        }
    }
    found
}

#[cfg(test)]
mod tests {
    use std::path::PathBuf;
    use std::sync::Arc;

    use crate::fs::{FileSystem, MemoryFs};
    use crate::root::RootOptions;
    use crate::validate::{Options, validate};
    use crate::workspace::{Options as WorkspaceOptions, Workspace};

    /// A Sentinel rule whose lookback is its frequency, under `sentinel.toml`.
    fn findings(sentinel_toml: &str) -> Vec<(String, Vec<String>, String)> {
        findings_of(sentinel_toml, "STAGING", "")
    }

    /// [`findings`] of a rule whose block has `status` and the YAML lines
    /// `block` too.
    fn findings_of(
        sentinel_toml: &str,
        status: &str,
        block: &str,
    ) -> Vec<(String, Vec<String>, String)> {
        every_finding(sentinel_toml, status, block)
            .into_iter()
            .filter(|(code, ..)| code.starts_with("modifier_"))
            .collect()
    }

    /// The workspace of that rule, with `exclusions.toml` when `exclusions`
    /// holds its text.
    fn opened(
        sentinel_toml: &str,
        status: &str,
        block: &str,
        exclusions: Option<&str>,
    ) -> Workspace {
        let fs = Arc::new(MemoryFs::new());
        fs.create_dir("/ws/.opentide/configurations/platforms");
        fs.write(
            "/ws/.opentide/configurations/platforms/sentinel.toml",
            sentinel_toml.to_owned(),
        );
        if let Some(file) = exclusions {
            fs.write(
                "/ws/.opentide/configurations/exclusions.toml",
                file.to_owned(),
            );
        }
        fs.create_dir("/ws/objects/rules");
        fs.write(
            "/ws/objects/rules/r.yaml",
            format!(
                "name: R\nmetadata:\n  uuid: 00000000-0000-4000-8000-000000000001\n  \
                 schema: rule::1.1\nconfigurations:\n  sentinel:\n    status: {status}\n    \
                 query: SecurityEvent\n    scheduling:\n      frequency: 1h\n      \
                 lookback: 1h\n{block}"
            ),
        );
        Workspace::open(
            Arc::clone(&fs) as Arc<dyn FileSystem>,
            WorkspaceOptions {
                roots: RootOptions {
                    repo: Some(PathBuf::from("/ws")),
                    cwd: PathBuf::from("/ws"),
                    ..RootOptions::default()
                },
            },
        )
        .unwrap()
    }

    /// Every finding of the rule [`findings_of`] writes.
    fn every_finding(
        sentinel_toml: &str,
        status: &str,
        block: &str,
    ) -> Vec<(String, Vec<String>, String)> {
        let ws = opened(sentinel_toml, status, block, None);
        validate(&ws, &Options::default())
            .report
            .issues
            .into_iter()
            .map(|issue| (issue.code, issue.field_path, issue.message))
            .collect()
    }

    const TENANTS: &str = "[platform]\nenabled = true\n\n[[tenants]]\nname = \"lab\"\n\n\
                           [[tenants]]\nname = \"prod\"\n\n[[tenants]]\nname = \"manual\"\n\
                           manual = true\n";

    #[test]
    fn a_modifier_that_makes_an_exclusion_unsafe_on_a_tenant_is_found_there() {
        // The written block takes the entry; the block `lab` receives alerts
        // on fewer results, which an entry can cause.
        let toml = format!(
            "{TENANTS}\n[[modifiers]]\nname = \"quiet lab\"\n[modifiers.conditions]\n\
             tenants = [\"lab\"]\n[modifiers.set]\ntrigger.operator = \"LessThan\"\n\
             trigger.threshold = 5\n"
        );
        let entry = "    exclusions:\n      - name: scanner\n        reason: r\n        \
                     owner: o\n        match: [{field: Account, is: a}]\n";
        let found: Vec<_> = every_finding(&toml, "STAGING", entry)
            .into_iter()
            .filter(|(code, ..)| code == "exclusion_adds_alerts")
            .collect();
        assert_eq!(found.len(), 1, "{found:?}");
        let (_, path, message) = &found[0];
        assert_eq!(path.join("."), "configurations.sentinel.exclusions.0.match");
        assert!(
            message.contains("`trigger.operator: LessThan`")
                && message.ends_with(r#"(on tenant "lab", after modifier "quiet lab")"#),
            "{message}"
        );
    }

    #[test]
    fn a_modifier_that_makes_a_file_entry_unsafe_is_found_on_the_entry_in_the_file() {
        // The block has no `exclusions` key to put the finding on: the entry
        // is in exclusions.toml.
        let toml = format!(
            "{TENANTS}\n[[modifiers]]\nname = \"quiet lab\"\n[modifiers.conditions]\n\
             tenants = [\"lab\"]\n[modifiers.set]\ntrigger.operator = \"LessThan\"\n\
             trigger.threshold = 5\n"
        );
        let file = "[[exclusions]]\nname = \"scanner\"\nreason = \"r\"\nowner = \"o\"\n\
                    expires = 2999-01-01\n[exclusions.conditions]\n\
                    rules = [\"00000000-0000-4000-8000-000000000001\"]\n\
                    [[exclusions.match.sentinel]]\nfield = \"Account\"\nis = \"a\"\n";
        let ws = opened(&toml, "STAGING", "", Some(file));
        let entry_file = "/ws/.opentide/configurations/exclusions.toml";
        let checked = validate(&ws, &Options::default()).report.issues;
        let editor = ws.exclusion_file_report().0;
        for found in [checked, editor] {
            let found: Vec<_> = found
                .into_iter()
                .filter(|finding| finding.code == "exclusion_adds_alerts")
                .collect();
            assert_eq!(found.len(), 1, "{found:?}");
            let finding = &found[0];
            assert_eq!(finding.field_path.join("."), "exclusions.0.match.sentinel");
            assert_eq!(
                finding.file_path.as_deref(),
                Some(std::path::Path::new(entry_file))
            );
            assert!(
                finding
                    .message
                    .ends_with(r#"(on tenant "lab", after modifier "quiet lab")"#),
                "{}",
                finding.message
            );
        }
    }

    #[test]
    fn a_modifier_that_breaks_the_block_on_a_tenant_is_found_there() {
        // The frequency is a valid duration on its own: only beside the
        // rule's lookback is it wrong (D14).
        let found = findings(&format!(
            "{TENANTS}\n[[modifiers]]\nname = \"slow lab\"\n[modifiers.conditions]\n\
             tenants = [\"lab\"]\n[modifiers.set]\nscheduling.frequency = \"2h\"\n"
        ));
        assert_eq!(found.len(), 1, "{found:?}");
        let (code, path, message) = &found[0];
        assert_eq!(code, super::CODE);
        assert_eq!(path[..2], ["configurations", "sentinel"]);
        assert!(
            message.ends_with(r#"(on tenant "lab", after modifier "slow lab")"#),
            "{message}"
        );
    }

    #[test]
    fn tenants_that_receive_one_block_share_one_finding() {
        let found = findings(&format!(
            "{TENANTS}\n[[modifiers]]\n[modifiers.conditions]\nstatus = [\"STAGING\"]\n\
             [modifiers.set]\nscheduling.frequency = \"2h\"\n"
        ));
        assert_eq!(found.len(), 1, "{found:?}");
        // A manual tenant takes only the rules that name it.
        assert!(
            found[0]
                .2
                .ends_with(r#"(on tenants "lab", "prod", after modifier #1)"#),
            "{}",
            found[0].2
        );
    }

    /// The tail of the one finding of `found`.
    fn tenants_named(found: &[(String, Vec<String>, String)]) -> &str {
        assert_eq!(found.len(), 1, "{found:?}");
        let message = &found[0].2;
        message
            .rsplit_once("(on ")
            .map_or(message.as_str(), |(_, tail)| tail)
    }

    #[test]
    fn a_manual_tenant_counts_when_the_block_names_it() {
        let modifier = "[[modifiers]]\n[modifiers.conditions]\ndefault = true\n\
                        [modifiers.set]\nscheduling.frequency = \"2h\"\n";
        let found = findings_of(
            &format!("{TENANTS}\n{modifier}"),
            "STAGING",
            "    tenants: [manual]\n",
        );
        assert_eq!(
            tenants_named(&found),
            r#"tenants "lab", "prod", "manual", after modifier #1)"#
        );
    }

    #[test]
    fn a_flags_condition_reads_the_block_s_flags() {
        let modifier = "[[modifiers]]\nname = \"slow\"\n[modifiers.conditions]\n\
                        flags = [\"slow\"]\n[modifiers.set]\nscheduling.frequency = \"2h\"\n";
        let toml = format!("{TENANTS}\n{modifier}");
        assert_eq!(
            tenants_named(&findings_of(&toml, "STAGING", "    flags: [slow]\n")),
            r#"tenants "lab", "prod", after modifier "slow")"#
        );
        assert_eq!(findings_of(&toml, "STAGING", "    flags: [fast]\n"), []);
        assert_eq!(findings_of(&toml, "STAGING", ""), []);
    }

    #[test]
    fn a_modifier_whose_status_is_unknown_never_applies() {
        // `modifier_invalid` reports the condition; the modifier is not
        // applied, even to a rule that holds that status.
        let modifier = "[[modifiers]]\n[modifiers.conditions]\nstatus = [\"WEIRD\"]\n\
                        [modifiers.set]\nscheduling.frequency = \"2h\"\n";
        let found = findings_of(&format!("{TENANTS}\n{modifier}"), "WEIRD", "");
        assert!(
            found.iter().all(|(code, ..)| code != super::CODE),
            "{found:?}"
        );
    }

    #[test]
    fn a_modifier_that_keeps_the_block_valid_or_does_not_apply_is_silent() {
        for modifiers in [
            "[[modifiers]]\n[modifiers.conditions]\ndefault = true\n[modifiers.set]\n\
             scheduling.frequency = \"30m\"\n",
            "[[modifiers]]\n[modifiers.conditions]\nstatus = [\"PRODUCTION\"]\n\
             [modifiers.set]\nscheduling.frequency = \"2h\"\n",
        ] {
            assert!(findings(&format!("{TENANTS}\n{modifiers}")).is_empty());
        }
    }
}
