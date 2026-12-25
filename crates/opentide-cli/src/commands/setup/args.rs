//! The `setup` commands' options, from the clap derive structs of
//! `tree.rs`: what a command takes is read off its typed struct, and
//! `ArgMatches` is asked only where an option came from (`app/setup.rs`).

use clap::ValueEnum;
use opentide_schema::platforms::PlatformId;

use super::files::RepoOptions;
use super::run::GroupArgs;
use super::{DriftFlags, ExclusionsFlags};
use crate::tree::{
    Ci, CiPlatform, Mcp, SetupArgs, SetupMcpArgs, SetupPipelineFields, SetupPlatformsArgs,
    SetupRepoFields, SetupSkillsArgs, Skills,
};

impl From<&SetupPipelineFields> for ExclusionsFlags {
    fn from(pipeline: &SetupPipelineFields) -> Self {
        ExclusionsFlags {
            schedule: pipeline.exclusions_schedule.clone(),
            rearm: pipeline.exclusions_rearm.get(),
            pr: pipeline.exclusions_pr.get(),
            issue: pipeline.exclusions_issue.get(),
            unused: pipeline.exclusions_unused.clone(),
        }
    }
}

/// The names the command line spells `values` with, each once, in order.
fn names<T: ValueEnum>(values: &[T]) -> Vec<String> {
    let mut out: Vec<String> = Vec::new();
    for value in values.iter().filter_map(ValueEnum::to_possible_value) {
        let name = value.get_name().to_owned();
        if !out.contains(&name) {
            out.push(name);
        }
    }
    out
}

impl From<&SetupPipelineFields> for DriftFlags {
    fn from(pipeline: &SetupPipelineFields) -> Self {
        DriftFlags {
            strategy: match pipeline.drift_strategy {
                Some(crate::tree::DriftStrategy::Release) => {
                    Some(opentide_compile::ci::DriftStrategy::Release)
                }
                Some(crate::tree::DriftStrategy::Preview) => {
                    Some(opentide_compile::ci::DriftStrategy::Preview)
                }
                _ => None,
            },
            strategy_all: pipeline.drift_strategy == Some(crate::tree::DriftStrategy::All),
            platforms: names_in_order(&pipeline.drift_platform),
            schedule: pipeline.drift_schedule.clone(),
            issue: pipeline.drift_issue.get(),
            fix_pr: pipeline.drift_fix_pr.get(),
        }
    }
}

/// The names the command line spells `values` with, as typed (repeats kept).
fn names_in_order<T: ValueEnum>(values: &[T]) -> Vec<String> {
    values
        .iter()
        .filter_map(ValueEnum::to_possible_value)
        .map(|value| value.get_name().to_owned())
        .collect()
}

impl From<&SetupRepoFields> for RepoOptions {
    fn from(fields: &SetupRepoFields) -> Self {
        RepoOptions {
            name: fields.name.as_deref().map(|name| name.trim().to_owned()),
            org: fields.org.clone(),
            description: fields.description.clone(),
            // Not deduplicated: the wizard and the scaffold see them as typed.
            platforms: fields
                .platform
                .iter()
                .filter_map(ValueEnum::to_possible_value)
                .map(|value| value.get_name().to_owned())
                .collect(),
        }
    }
}

impl Ci {
    /// The provider `--ci` writes a pipeline for; `None` for `--ci none`,
    /// which writes none.
    pub fn provider(self) -> Option<opentide_compile::ci::Provider> {
        use opentide_compile::ci::Provider;
        match self {
            Ci::Github => Some(Provider::GitHub),
            Ci::Gitlab => Some(Provider::GitLab),
            Ci::Azure => Some(Provider::Azure),
            Ci::None => None,
        }
    }
}

impl From<CiPlatform> for opentide_compile::ci::Provider {
    fn from(platform: CiPlatform) -> Self {
        match platform {
            CiPlatform::Github => Self::GitHub,
            CiPlatform::Gitlab => Self::GitLab,
            CiPlatform::Azure => Self::Azure,
        }
    }
}

impl From<&SetupArgs> for GroupArgs {
    fn from(args: &SetupArgs) -> Self {
        let pipeline = &args.pipeline;
        GroupArgs {
            path: args.path.clone(),
            repo: RepoOptions::from(&args.repo),
            ci: args.ci,
            pipeline: None,
            staging: pipeline.staging.or(true),
            inflight: pipeline.inflight.or(true),
            sharing: pipeline.sharing.or(false),
            lint_changed: pipeline.lint_changed.or(false),
            explorer_pages: pipeline.explorer_pages.or(false),
            variable_group: pipeline.variable_group.clone(),
            app_token: pipeline.app_token.get(),
            prune: pipeline.prune.get(),
            drift: pipeline.drift.get(),
            drift_flags: DriftFlags::from(pipeline),
            exclusions: pipeline.exclusions.get(),
            exclusions_flags: ExclusionsFlags::from(pipeline),
            backtest: pipeline.backtest.get(),
            promotion: pipeline.promotion.get(),
            promotion_target: pipeline.promotion_target.clone(),
            python_version: pipeline.python_version.clone(),
            default_branch: pipeline.default_branch.clone(),
            vscode_setup: args.vscode_setup,
            mcp: names::<Mcp>(&args.mcp),
            skills: names::<Skills>(&args.skills),
            plugin: args.plugin,
            hooks: args.hooks,
            env: args.env,
            plan: args.plan,
            yes: args.yes,
        }
    }
}

impl SetupPlatformsArgs {
    /// The ids of the platforms the flags enable, in the platform table's
    /// order.
    pub fn enabled(&self) -> Vec<String> {
        let on = |platform: &PlatformId| match platform {
            PlatformId::Sentinel => self.sentinel,
            PlatformId::MicrosoftDefender => self.microsoft_defender,
            PlatformId::Splunk => self.splunk,
            PlatformId::SentinelOne => self.sentinel_one,
            PlatformId::Crowdstrike => self.crowdstrike,
            PlatformId::Harfanglab => self.harfanglab,
            PlatformId::CarbonBlackCloud => self.carbon_black_cloud,
            PlatformId::Elastic => self.elastic,
            PlatformId::Sysdig => self.sysdig,
            PlatformId::Bitdefender => self.bitdefender,
            PlatformId::Graylog => self.graylog,
            PlatformId::Exabeam => self.exabeam,
            PlatformId::GoogleSecops => self.google_secops,
            PlatformId::Datadog => self.datadog,
            PlatformId::Rapid7 => self.rapid7,
        };
        PlatformId::ALL
            .into_iter()
            .filter(on)
            .map(|platform| platform.as_str().to_owned())
            .collect()
    }
}

impl SetupMcpArgs {
    /// The hosts the flags name, in the flags' order.
    pub fn hosts(&self) -> Vec<String> {
        [
            ("vscode", self.vscode),
            ("cursor", self.cursor),
            ("claude-code", self.claude_code),
            ("claude-desktop", self.claude_desktop),
            ("generic", self.generic),
        ]
        .into_iter()
        .filter(|(_, on)| *on)
        .map(|(host, _)| host.to_owned())
        .collect()
    }
}

impl From<&SetupSkillsArgs> for super::skills::Options {
    fn from(args: &SetupSkillsArgs) -> Self {
        use super::skills::Target;
        let targets = [
            (args.cursor, Target::Cursor),
            (args.claude_code, Target::ClaudeCode),
            (args.generic, Target::Generic),
            (args.github_copilot, Target::GithubCopilot),
        ]
        .into_iter()
        .filter(|(on, _)| *on)
        .map(|(_, target)| target)
        .collect();
        Self {
            targets,
            slugs: args.install.clone(),
            all: args.all_skills,
            name: args.name.clone(),
            org: args.org.clone(),
            description: args.description.clone(),
            plugin: args.plugin,
        }
    }
}

#[cfg(test)]
mod tests {
    use clap::Parser as _;

    use super::*;
    use crate::tree::{Cli, RootCommand, SetupCommand};

    fn parse(words: &[&str]) -> SetupArgs {
        let words = std::iter::once("opentide").chain(words.iter().copied());
        match Cli::try_parse_from(words).map(|cli| cli.command) {
            Ok(Some(RootCommand::Setup(args))) => *args,
            other => panic!("not a setup command: {other:?}"),
        }
    }

    #[test]
    fn platform_flags_are_listed_in_the_tables_order() {
        let args = parse(&["setup", "platforms", "--google-secops", "--sentinel"]);
        let Some(SetupCommand::Platforms(platforms)) = args.command else {
            panic!("not setup platforms");
        };
        assert_eq!(platforms.enabled(), ["sentinel", "google_secops"]);
    }

    #[test]
    fn each_ci_choice_reaches_the_group_as_its_provider() {
        use opentide_compile::ci::Provider;
        for (word, provider) in [
            ("github", Some(Provider::GitHub)),
            ("gitlab", Some(Provider::GitLab)),
            ("azure", Some(Provider::Azure)),
            ("none", None),
        ] {
            let group = GroupArgs::from(&parse(&["setup", "--ci", word]));
            assert_eq!(group.ci.and_then(Ci::provider), provider, "--ci {word}");
        }
        assert_eq!(GroupArgs::from(&parse(&["setup"])).ci, None);
    }

    /// The group of `setup` and the flags of `typed`, as the command line
    /// parses them.
    fn group_of<P: crate::tree::toggle::Pair>(typed: &[bool]) -> GroupArgs {
        use clap::FromArgMatches as _;
        let matches = crate::tree::toggle::spellings::matches::<P>(&["setup"], typed);
        match Cli::from_arg_matches(&matches).map(|cli| cli.command) {
            Ok(Some(RootCommand::Setup(args))) => GroupArgs::from(&*args),
            other => panic!("not a setup command: {other:?}"),
        }
    }

    #[test]
    fn each_flag_pair_reaches_the_group_as_its_two_flags_did() {
        // #1967: what the group got from the two booleans of each pair
        // before they became one `Toggle`, for every spelling clap accepts:
        // `on` and `off` are whether that flag of the pair was typed last.
        use crate::tree::toggle::spellings::SPELLINGS;
        use crate::tree::{
            AppToken, ExplorerPages, Inflight, LintChanged, Promotion, Prune, Sharing, Staging,
        };
        let choice = |on: bool, off: bool| {
            if on {
                Some(true)
            } else if off {
                Some(false)
            } else {
                None
            }
        };
        for (typed, _) in SPELLINGS {
            let on = typed.last() == Some(&true);
            let off = typed.last() == Some(&false);
            assert_eq!(group_of::<Staging>(typed).staging, !off, "{typed:?}");
            assert_eq!(group_of::<Inflight>(typed).inflight, !off, "{typed:?}");
            assert_eq!(group_of::<Sharing>(typed).sharing, on, "{typed:?}");
            assert_eq!(group_of::<LintChanged>(typed).lint_changed, on, "{typed:?}");
            assert_eq!(
                group_of::<ExplorerPages>(typed).explorer_pages,
                on,
                "{typed:?}"
            );
            assert_eq!(
                group_of::<AppToken>(typed).app_token,
                choice(on, off),
                "{typed:?}"
            );
            assert_eq!(group_of::<Prune>(typed).prune, choice(on, off), "{typed:?}");
            assert_eq!(
                group_of::<Promotion>(typed).promotion,
                choice(on, off),
                "{typed:?}"
            );
        }
    }

    #[test]
    fn mcp_hosts_keep_the_flags_order() {
        let args = parse(&["setup", "mcp", "--generic", "--vscode"]);
        let Some(SetupCommand::Mcp(mcp)) = args.command else {
            panic!("not setup mcp");
        };
        assert_eq!(mcp.hosts(), ["vscode", "generic"]);
    }

    #[test]
    fn the_group_deduplicates_hosts_and_keeps_repeated_platforms() {
        let args = parse(&[
            "setup",
            "--mcp",
            "cursor",
            "--mcp",
            "cursor",
            "--platform",
            "elastic",
            "--platform",
            "elastic",
            "--no-staging",
            "--promotion",
        ]);
        let group = GroupArgs::from(&args);
        assert_eq!(group.mcp, ["cursor"]);
        assert_eq!(group.repo.platforms, ["elastic", "elastic"]);
        assert!(!group.staging);
        assert_eq!(group.promotion, Some(true));
        assert_eq!(group.python_version, "3.12");
    }

    #[test]
    fn every_platform_of_the_table_has_a_flag_that_enables_it() {
        for id in opentide_schema::platforms::IDS {
            let flag = format!("--{}", id.replace('_', "-"));
            let args = parse(&["setup", "platforms", &flag]);
            let Some(SetupCommand::Platforms(platforms)) = args.command else {
                panic!("not setup platforms");
            };
            assert_eq!(platforms.enabled(), [id], "{flag}");
        }
    }
}
