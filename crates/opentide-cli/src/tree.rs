//! The command tree of `opentide`, in clap derive (plan §3 invariant 1).
//!
//! Every path, option, type, choice, default and environment variable is
//! declared here, hidden ones included. A command's port (UC-3.5, UC-3.6)
//! changes its struct here. `opentide --json commands` is generated from it
//! ([`crate::catalog`]), and its snapshot case (`commands` in
//! `tests/golden/cases.toml`) holds that document byte for byte.
//!
//! What clap cannot say about an argument, the catalogue reads from
//! `tree_meta.rs`: the negative flag of a pair (`--publish` /
//! `--no-publish`) and a default that is not the flag's (`null`, `true`, `[]`).
//! `long_about = ""` marks a command whose help text is empty: the catalogue's
//! `help` is `""` and its `summary` the `about` line.

#![expect(
    missing_docs,
    reason = "the fields and variants are the command line; each one's help is its documentation"
)]
#![expect(
    clippy::struct_excessive_bools,
    reason = "a command's flags are one field each, as clap parses them"
)]

use clap::{Args, Parser, Subcommand, ValueEnum};

pub mod toggle;

pub use toggle::Toggle;

// The `--x` / `--no-x` pairs: one `Toggle` field each (#1967).

toggle::pair! {
    /// `--staging` / `--no-staging`.
    Staging {
        on: ("staging", "staging", "Deploy to staging tenants from pull requests"),
        off: ("no_staging", "no-staging", "Turn --staging off"),
    }
}

toggle::pair! {
    /// `--inflight` / `--no-inflight`.
    Inflight {
        on: ("inflight", "inflight", "Update .opentide/inflight/ preview shards on pull requests"),
        off: ("no_inflight", "no-inflight", "Turn --inflight off"),
    }
}

toggle::pair! {
    /// `--sharing` / `--no-sharing`.
    Sharing {
        on: ("sharing", "sharing", "Share changed objects on the default branch (off unless selected)"),
        off: ("no_sharing", "no-sharing", "Turn --sharing off"),
    }
}

toggle::pair! {
    /// `--lint-changed` / `--lint-all`.
    LintChanged {
        on: ("lint_changed", "lint-changed", "Gate lint on the object files each run changes, so a catalogue with inherited findings can adopt it (validate still checks every file)"),
        off: ("lint_all", "lint-all", "Turn --lint-changed off"),
    }
}

toggle::pair! {
    /// `--promotion` / `--no-promotion`.
    Promotion {
        on: ("promotion", "promotion", "Write [promotion] enabled in deployment.toml. Omit to keep the repository's setting."),
        off: ("no_promotion", "no-promotion", "Turn --promotion off"),
    }
}

toggle::pair! {
    /// `--explorer-pages` / `--no-explorer-pages`.
    ExplorerPages {
        on: ("explorer_pages", "explorer-pages", "Include GitHub Pages explorer build and deploy jobs"),
        off: ("no_explorer_pages", "no-explorer-pages", "Turn --explorer-pages off"),
    }
}

toggle::pair! {
    /// `--app-token` / `--no-app-token`.
    AppToken {
        on: ("app_token", "app-token", "GitHub Actions: the jobs that push to the default branch check out and push with a GitHub App token (variable OPENTIDE_APP_CLIENT_ID, secret OPENTIDE_APP_PRIVATE_KEY) instead of GITHUB_TOKEN; omit to keep what the existing pipeline has (ignored with a warning for gitlab and azure)"),
        off: ("no_app_token", "no-app-token", "Turn --app-token off, including one the existing pipeline records"),
    }
}

toggle::pair! {
    /// `--drift` / `--no-drift`.
    Drift {
        on: ("drift", "drift", "Add the nightly drift run: opentide drift on a schedule, one issue kept open while a tenant is out of step (a file of its own on GitHub and Azure, a scheduled job on GitLab); omit to keep what the existing pipeline has"),
        off: ("no_drift", "no-drift", "Turn --drift off, including one the existing pipeline records"),
    }
}

toggle::pair! {
    /// `--drift-issue` / `--no-drift-issue`.
    DriftIssue {
        on: ("drift_issue", "drift-issue", "The drift run opens, updates and closes one issue (the default, unless the existing pipeline records --no-drift-issue); with --drift only"),
        off: ("no_drift_issue", "no-drift-issue", "The drift run only fails and keeps its reports, and opens no issue; recorded in the pipeline's header, so a regenerate keeps it until --drift-issue"),
    }
}

toggle::pair! {
    /// `--drift-fix-pr` / `--no-drift-fix-pr`.
    DriftFixPr {
        on: ("drift_fix_pr", "drift-fix-pr", "The drift run writes the findings whose drift policy says `repository` back on a branch and opens a pull request (opentide drift fix --only repository --yes), never a commit to the default branch; needs an opentide release that has `drift fix`; with --drift only. Recorded in the pipeline's header, so a regenerate keeps it"),
        off: ("no_drift_fix_pr", "no-drift-fix-pr", "Turn --drift-fix-pr off, including one the existing pipeline records"),
    }
}

toggle::pair! {
    /// `--exclusions` / `--no-exclusions`.
    Exclusions {
        on: ("exclusions", "exclusions", "Add the nightly exclusions job: opentide exclusions hygiene on a schedule, which re-arms what expired, keeps an issue and opens the clean-up pull request (a file of its own on GitHub and Azure, a scheduled job on GitLab); omit to keep what the existing pipeline has"),
        off: ("no_exclusions", "no-exclusions", "Turn --exclusions off, including one the existing pipeline records"),
    }
}

toggle::pair! {
    /// `--exclusions-rearm` / `--no-exclusions-rearm`.
    ExclusionsRearm {
        on: ("exclusions_rearm", "exclusions-rearm", "The exclusions job deploys what is stale with the production credentials (the default, unless the existing pipeline records --no-exclusions-rearm); with --exclusions only"),
        off: ("no_exclusions_rearm", "no-exclusions-rearm", "The exclusions job only reports what is stale and holds no tenant credential"),
    }
}

toggle::pair! {
    /// `--exclusions-pr` / `--no-exclusions-pr`.
    ExclusionsPr {
        on: ("exclusions_pr", "exclusions-pr", "The exclusions job opens a pull request that removes the expired entries (the default, unless the existing pipeline records --no-exclusions-pr); with --exclusions only"),
        off: ("no_exclusions_pr", "no-exclusions-pr", "The exclusions job opens no clean-up pull request"),
    }
}

toggle::pair! {
    /// `--exclusions-issue` / `--no-exclusions-issue`.
    ExclusionsIssue {
        on: ("exclusions_issue", "exclusions-issue", "The exclusions job keeps one issue while an entry or a target needs a person (the default, unless the existing pipeline records --no-exclusions-issue; Azure Pipelines has no issue); with --exclusions only"),
        off: ("no_exclusions_issue", "no-exclusions-issue", "The exclusions job opens no issue"),
    }
}

toggle::pair! {
    /// `--backtest` / `--no-backtest`.
    Backtest {
        on: ("backtest", "backtest", "Add one backtest step per platform that can backtest: opentide backtest --changed on pull requests, its report the run's summary (a merge request note on GitLab); the default for a new pipeline; omit to keep what the existing pipeline has"),
        off: ("no_backtest", "no-backtest", "Turn --backtest off, including one the existing pipeline records"),
    }
}

toggle::pair! {
    /// `--prune` / `--no-prune`.
    Prune {
        on: ("prune", "prune", "The production job's RELEASE deploy retires the rules whose file the push deleted (deploy --prune); the default, unless the existing pipeline records --no-prune"),
        off: ("no_prune", "no-prune", "The production job only warns about rules whose file the push deleted; recorded in the pipeline's header, so a regenerate keeps it until --prune"),
    }
}

toggle::pair! {
    /// `--install` / `--no-install`.
    Install {
        on: ("install", "install", "Install .git/hooks/pre-commit when this path is a Git repository"),
        off: ("no_install", "no-install", "Turn --install off"),
    }
}

toggle::pair! {
    /// `--publish` / `--no-publish`.
    Publish {
        on: ("publish", "publish", "Override the block publish flag."),
        off: ("no_publish", "no-publish", "Turn --publish off"),
    }
}

toggle::pair! {
    /// `--keep-deprecated` / `--drop-deprecated`.
    KeepDeprecated {
        on: ("keep_deprecated", "keep-deprecated", "Include rules whose status maps to DISABLEMENT or DELETION, so a RELEASE run disables or deletes them. Default: on, off with --all"),
        off: ("drop_deprecated", "drop-deprecated", "Turn --keep-deprecated off"),
    }
}

toggle::pair! {
    /// `--verify` / `--no-verify`.
    Verify {
        on: ("verify", "verify", "Read each rule the run wrote back from its tenant and check the tenant holds it as sent (RFC 0034). Default: on. A rule the tenant does not hold as sent is a deploy_unverified warning; nothing is written again"),
        off: ("no_verify", "no-verify", "Do not read the written rules back: the run ends at the writes"),
    }
}

toggle::pair! {
    /// `--include-prebuilt` / `--custom-only`.
    IncludePrebuilt {
        on: ("include_prebuilt", "include-prebuilt", "Include prebuilt rules converted to custom rules with derived UUIDs"),
        off: ("custom_only", "custom-only", "Turn --include-prebuilt off"),
    }
}

/// The word the command line spells `value` with (`microsoft_defender`).
pub fn spelled<T: ValueEnum>(value: &T) -> String {
    value
        .to_possible_value()
        .map(|value| value.get_name().to_owned())
        .unwrap_or_default()
}

impl From<Check> for opentide_workspace::validate::Check {
    fn from(check: Check) -> Self {
        match check {
            Check::IdUniqueness => Self::IdUniqueness,
            Check::UuidFormat => Self::UuidFormat,
            Check::Schema => Self::Schema,
            Check::Cve => Self::Cve,
            Check::SharingConfig => Self::SharingConfig,
            Check::Configuration => Self::Configuration,
            Check::Queries => Self::Queries,
        }
    }
}

impl From<Check2> for opentide_workspace::lint::LintCheck {
    // unproved(no-decision): one name for each name
    fn from(check: Check2) -> Self {
        match check {
            Check2::Filenames => Self::Filenames,
            Check2::Metadata => Self::Metadata,
            Check2::Recommended => Self::Recommended,
            Check2::Placeholders => Self::Placeholders,
            Check2::Queries => Self::Queries,
            Check2::Rules => Self::Rules,
        }
    }
}

impl From<ReportFormat> for crate::render::report::ReportFormat {
    fn from(format: ReportFormat) -> Self {
        match format {
            ReportFormat::Text => Self::Text,
            ReportFormat::Sarif => Self::Sarif,
            ReportFormat::Codequality => Self::Codequality,
        }
    }
}

/// A string option whose choices the catalogue lists but the command checks
/// itself, with its own message (`validate --type`: "Unknown object
/// type(s): …"): clap accepts any value and still knows the choices.
#[derive(Clone, Debug)]
pub struct CommandChecked(pub &'static [&'static str]);

impl clap::builder::TypedValueParser for CommandChecked {
    type Value = String;

    fn parse_ref(
        &self,
        cmd: &clap::Command,
        arg: Option<&clap::Arg>,
        value: &std::ffi::OsStr,
    ) -> Result<String, clap::Error> {
        clap::builder::StringValueParser::new().parse_ref(cmd, arg, value)
    }

    fn possible_values(
        &self,
    ) -> Option<Box<dyn Iterator<Item = clap::builder::PossibleValue> + '_>> {
        Some(Box::new(
            self.0
                .iter()
                .map(|name| clap::builder::PossibleValue::new(*name)),
        ))
    }
}

/// `--platform` of the commands that reach a platform's tenants (`query`,
/// `validate query`, `deploy`): one of [`Platform`]'s values, or a platform
/// plugin's identifier when the run loaded plugins (UC-4.5, #835). The
/// catalogue lists the built-in platforms, and any other value fails as
/// [`Platform`]'s parser fails it.
#[derive(Clone, Debug)]
pub struct PlatformName;

/// What [`PlatformName`] parses: a platform's identifier. A type of its own,
/// not `String`, so the catalogue reads the option as a choice.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PlatformValue(pub String);

impl clap::builder::TypedValueParser for PlatformName {
    type Value = PlatformValue;

    fn parse_ref(
        &self,
        cmd: &clap::Command,
        arg: Option<&clap::Arg>,
        value: &std::ffi::OsStr,
    ) -> Result<PlatformValue, clap::Error> {
        match clap::builder::EnumValueParser::<Platform>::new().parse_ref(cmd, arg, value) {
            Ok(platform) => Ok(PlatformValue(
                platform
                    .to_possible_value()
                    .map(|value| value.get_name().to_owned())
                    .unwrap_or_default(),
            )),
            Err(error) => match value.to_str() {
                Some(name) if crate::plugins::is_plugin(name) => Ok(PlatformValue(name.to_owned())),
                _ => Err(error),
            },
        }
    }

    fn possible_values(
        &self,
    ) -> Option<Box<dyn Iterator<Item = clap::builder::PossibleValue> + '_>> {
        Some(Box::new(
            Platform::value_variants()
                .iter()
                .filter_map(ValueEnum::to_possible_value),
        ))
    }
}

/// The values of `Check`, as the command line spells them.
#[derive(Clone, Copy, Debug, PartialEq, Eq, ValueEnum)]
pub enum Check {
    #[value(name = "id-uniqueness")]
    IdUniqueness,
    #[value(name = "uuid-format")]
    UuidFormat,
    #[value(name = "schema")]
    Schema,
    #[value(name = "cve")]
    Cve,
    #[value(name = "sharing-config")]
    SharingConfig,
    #[value(name = "configuration")]
    Configuration,
    #[value(name = "queries")]
    Queries,
}

/// The values of `setup ci --drift-strategy`, as the command line spells
/// them: the tenants the nightly drift run compares.
#[derive(Clone, Copy, Debug, PartialEq, Eq, ValueEnum)]
pub enum DriftStrategy {
    #[value(name = "RELEASE")]
    Release,
    #[value(name = "PREVIEW")]
    Preview,
    #[value(name = "all")]
    All,
}

/// The values of `Queries`, as the command line spells them.
#[derive(Clone, Copy, Debug, PartialEq, Eq, ValueEnum)]
pub enum Queries {
    #[value(name = "error")]
    Error,
    #[value(name = "warn")]
    Warn,
    #[value(name = "off")]
    Off,
}

/// The values of `validate query --position`, as the command line spells
/// them: where a query file's query will sit.
#[derive(Clone, Copy, Debug, PartialEq, Eq, ValueEnum)]
pub enum Position {
    #[value(name = "search")]
    Search,
    #[value(name = "rule")]
    Rule,
}

/// The values of `ReportFormat`, as the command line spells them.
#[derive(Clone, Copy, Debug, PartialEq, Eq, ValueEnum)]
pub enum ReportFormat {
    #[value(name = "text")]
    Text,
    #[value(name = "sarif")]
    Sarif,
    #[value(name = "codequality")]
    Codequality,
}

/// The values of `Platform`, as the command line spells them: the built-in
/// platforms of the registry ([`opentide_schema::platforms::PlatformId`]),
/// in its order.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Platform(pub opentide_schema::platforms::PlatformId);

/// Every [`Platform`], in the registry's order.
const PLATFORM_VALUES: [Platform; opentide_schema::platforms::COUNT] = {
    use opentide_schema::platforms::{COUNT, PlatformId};
    let mut out = [Platform(PlatformId::Sentinel); COUNT];
    let mut index = 0;
    while index < COUNT {
        out[index] = Platform(PlatformId::ALL[index]);
        index += 1;
    }
    out
};

impl ValueEnum for Platform {
    fn value_variants<'a>() -> &'a [Self] {
        &PLATFORM_VALUES
    }

    fn to_possible_value(&self) -> Option<clap::builder::PossibleValue> {
        Some(clap::builder::PossibleValue::new(self.0.as_str()))
    }
}

/// The values of `RowFormat`, as the command line spells them.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, ValueEnum)]
pub enum RowFormat {
    #[default]
    #[value(name = "table")]
    Table,
    #[value(name = "jsonl")]
    Jsonl,
    #[value(name = "csv")]
    Csv,
}

/// The values of `Check2`, as the command line spells them.
#[derive(Clone, Copy, Debug, PartialEq, Eq, ValueEnum)]
pub enum Check2 {
    #[value(name = "filenames")]
    Filenames,
    #[value(name = "metadata")]
    Metadata,
    #[value(name = "recommended")]
    Recommended,
    #[value(name = "placeholders")]
    Placeholders,
    #[value(name = "queries")]
    Queries,
    #[value(name = "rules")]
    Rules,
}

/// The values of `Ci`, as the command line spells them.
#[derive(Clone, Copy, Debug, PartialEq, Eq, ValueEnum)]
pub enum Ci {
    #[value(name = "github")]
    Github,
    #[value(name = "gitlab")]
    Gitlab,
    #[value(name = "azure")]
    Azure,
    #[value(name = "none")]
    None,
}

/// The values of `Mcp`, as the command line spells them.
#[derive(Clone, Copy, Debug, PartialEq, Eq, ValueEnum)]
pub enum Mcp {
    #[value(name = "vscode")]
    Vscode,
    #[value(name = "cursor")]
    Cursor,
    #[value(name = "claude-code")]
    ClaudeCode,
    #[value(name = "claude-desktop")]
    ClaudeDesktop,
    #[value(name = "generic")]
    Generic,
}

/// The values of `Skills`, as the command line spells them.
#[derive(Clone, Copy, Debug, PartialEq, Eq, ValueEnum)]
pub enum Skills {
    #[value(name = "cursor")]
    Cursor,
    #[value(name = "claude-code")]
    ClaudeCode,
    #[value(name = "generic")]
    Generic,
    #[value(name = "github-copilot")]
    GithubCopilot,
}

/// The values of `CiPlatform`, as the command line spells them.
#[derive(Clone, Copy, Debug, PartialEq, Eq, ValueEnum)]
pub enum CiPlatform {
    #[value(name = "github")]
    Github,
    #[value(name = "gitlab")]
    Gitlab,
    #[value(name = "azure")]
    Azure,
}

/// `opentide`: the root and its options.
#[derive(Parser)]
#[command(
    name = "opentide",
    about = "Spec-driven development for agentic detection engineering",
    after_help = "Examples:\n  $ opentide setup\n  $ opentide validate\n  $ opentide --json validate",
    subcommand_required = true,
    subcommand_value_name = "COMMAND",
    disable_version_flag = true
)]
pub struct Cli {
    #[arg(long = "repo", env = "OPENTIDE_REPO_ROOT", help = "Repository root")]
    pub repo: Option<String>,
    #[arg(
        long = "data",
        env = "OPENTIDE_DATA_ROOT",
        help = "Data root; only --technique completion reads it"
    )]
    pub data: Option<String>,
    #[arg(
        long = "debug",
        global = true,
        help = "Enable debug logging. Also OPENTIDE_DEBUG=1"
    )]
    pub debug: bool,
    #[arg(
        long = "quiet",
        global = true,
        help = "Print only the outcome line and errors"
    )]
    pub quiet: bool,
    #[arg(
        long = "verbose",
        global = true,
        help = "Also print notes, such as a missing optional field. --json always includes them"
    )]
    pub verbose: bool,
    #[arg(long = "no-color", global = true, help = "Disable colour")]
    pub no_color: bool,
    #[arg(
        long = "json",
        global = true,
        help = "Machine-readable output: one JSON object on stdout"
    )]
    pub json_output: bool,
    #[arg(
        long = "proxy",
        env = "OPENTIDE_PROXY",
        help = "HTTP(S) proxy URL (http://[user:pass@]host:port) for platform and lookup calls. Overrides HTTP_PROXY and HTTPS_PROXY; hosts in NO_PROXY are still reached directly."
    )]
    pub proxy: Option<String>,
    #[arg(
        long = "version",
        short = 'V',
        help = "Print the installed opentide version and exit"
    )]
    pub version: bool,
    #[arg(
        long = "install-completion",
        help = "Install completion; name a shell after it to pick one"
    )]
    pub install_completion: bool,
    #[arg(
        long = "show-completion",
        help = "Print the script instead; name a shell after it to pick one"
    )]
    pub show_completion: bool,
    #[command(subcommand)]
    pub command: Option<RootCommand>,
}

impl std::fmt::Debug for Cli {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Cli")
            .field("repo", &self.repo)
            .field("data", &self.data)
            .field("debug", &self.debug)
            .field("quiet", &self.quiet)
            .field("verbose", &self.verbose)
            .field("no_color", &self.no_color)
            .field("json_output", &self.json_output)
            .field("proxy", &crate::redact::proxy_shown(self.proxy.as_deref()))
            .field("version", &self.version)
            .field("install_completion", &self.install_completion)
            .field("show_completion", &self.show_completion)
            .field("command", &self.command)
            .finish()
    }
}

/// `opentide extract`.
#[derive(Debug, Args)]
pub struct ExtractArgs {
    #[command(subcommand)]
    pub command: Option<ExtractCommand>,
}

/// `opentide extract defender`.
#[derive(Debug, Args)]
pub struct ExtractDefenderArgs {}

/// `opentide extract sentinel`.
#[derive(Debug, Args)]
pub struct ExtractSentinelArgs {}

/// `opentide export`.
#[derive(Debug, Args)]
pub struct ExportArgs {
    #[command(subcommand)]
    pub command: Option<ExportCommand>,
}

/// `opentide export revisions`.
#[derive(Debug, Args)]
pub struct ExportRevisionsArgs {}

/// `opentide export objects`.
#[derive(Debug, Args)]
pub struct ExportObjectsArgs {}

/// `opentide export navigator`.
#[derive(Debug, Args)]
pub struct ExportNavigatorArgs {}

/// The options `opentide document` and each of its subcommands take.
#[derive(Debug, Args)]
pub struct DocumentOptions {
    #[arg(long = "output")]
    pub output: Option<String>,
    #[arg(long = "flavor")]
    pub flavor: Option<String>,
}

/// `opentide document`.
#[derive(Debug, Args)]
pub struct DocumentArgs {
    #[command(flatten)]
    pub options: DocumentOptions,
    #[command(subcommand)]
    pub command: Option<DocumentCommand>,
}

/// `opentide document index`.
#[derive(Debug, Args)]
pub struct DocumentIndexArgs {
    #[command(flatten)]
    pub options: DocumentOptions,
}

/// `opentide document threats`.
#[derive(Debug, Args)]
pub struct DocumentThreatsArgs {
    #[command(flatten)]
    pub options: DocumentOptions,
}

/// `opentide document objectives`.
#[derive(Debug, Args)]
pub struct DocumentObjectivesArgs {
    #[command(flatten)]
    pub options: DocumentOptions,
}

/// `opentide document rules`.
#[derive(Debug, Args)]
pub struct DocumentRulesArgs {
    #[command(flatten)]
    pub options: DocumentOptions,
}

/// `opentide serve`.
#[derive(Debug, Args)]
pub struct ServeArgs {}

/// `opentide lsp`.
#[derive(Debug, Args)]
pub struct LspArgs {
    #[command(subcommand)]
    pub command: Option<LspCommand>,
}

/// `opentide lsp start`.
#[derive(Debug, Args)]
pub struct LspStartArgs {
    #[arg(
        long = "stdio",
        help = "Speak on stdin and stdout: the only transport, accepted for editors that pass it"
    )]
    pub stdio: bool,
}

/// `opentide mcp`.
#[derive(Debug, Args)]
pub struct McpArgs {
    #[command(subcommand)]
    pub command: Option<McpCommand>,
}

/// `opentide mcp start`.
#[derive(Debug, Args)]
pub struct McpStartArgs {}

/// `opentide commands`.
#[derive(Debug, Args)]
pub struct CommandsArgs {}

/// `opentide explain`.
#[derive(Debug, Args)]
pub struct ExplainArgs {
    #[arg(
        help = "A diagnostic code, such as vocab_unknown. Omit it to list every code.",
        value_name = "code"
    )]
    pub code: Option<String>,
    #[command(subcommand)]
    pub command: Option<ExplainCommand>,
}

/// The subcommands of `opentide explain`.
#[derive(Debug, Subcommand)]
pub enum ExplainCommand {
    #[command(
        name = "query",
        about = "Explain what the engine does with a query or a rule",
        long_about = "Explain what the engine does with a query or a rule\n\nReads the query as the platform does and says what is not in its text: what\nthe vendor does not document, what cannot be computed, and each limit that\nthe engine adds. Then it prints what the query does, stage by stage. --json\ngives the query's module (mir::1.0). It contacts no tenant.",
        after_help = "Examples:\n  $ opentide explain query --platform sentinel 'SigninLogs | where ResultType != \"0\" | take 10'\n  $ opentide explain query --rule <rule-uuid>\n  $ opentide explain query --query-file hunting/lsass.kql"
    )]
    Query(ExplainQueryArgs),
}

/// `opentide explain query`.
#[derive(Debug, Args)]
pub struct ExplainQueryArgs {
    #[arg(
        help = "The query, in the platform's language. '-' reads it from stdin",
        value_name = "query"
    )]
    pub query: Option<String>,
    #[arg(
        long = "platform",
        help = "The platform the query runs on; with --rule or --file, explain only this platform's block",
        value_name = "PLATFORM",
        value_parser = PlatformName
    )]
    pub platform: Option<PlatformValue>,
    #[arg(
        long = "language",
        help = "The query's language, where the platform has several or --platform is not given"
    )]
    pub language: Option<String>,
    #[arg(
        long = "rule",
        help = "Explain the queries of this rule (by UUID), with when it runs and what it raises"
    )]
    pub rule: Option<String>,
    #[arg(long = "file", help = "Explain the queries of the rule in this file")]
    pub file: Option<String>,
    #[arg(long = "query-file", help = "Read the query from this file")]
    pub query_file: Option<String>,
    #[arg(
        long = "tenant",
        help = "With --rule or --file: explain the rule as this tenant gets it, with its modifiers and exclusions"
    )]
    pub tenant: Option<String>,
}

/// `opentide tui`.
#[derive(Debug, Args)]
pub struct TuiArgs {}

/// `opentide migrate`.
#[derive(Debug, Args)]
pub struct MigrateArgs {
    #[arg(
        long = "apply",
        help = "Rewrite the old exclusion entries (default: dry-run report)"
    )]
    pub apply: bool,
    #[arg(
        long = "exclusions-owner",
        help = "The owner of each old Sentinel or Defender exclusion that has none",
        value_name = "TEAM",
        value_parser = crate::commands::migrate_exclusions::owner
    )]
    pub exclusions_owner: Option<String>,
    #[arg(
        long = "exclusions-expire-in",
        help = "When each old exclusion of a tenant ends: days from today, as <n>d",
        value_name = "DAYS",
        value_parser = crate::commands::migrate_exclusions::days
    )]
    pub exclusions_expire_in: Option<i32>,
    #[command(subcommand)]
    pub command: Option<MigrateCommand>,
}

/// `opentide migrate vocab-scope`.
#[derive(Debug, Args)]
pub struct MigrateVocabScopeArgs {
    #[arg(long = "apply", help = "Rewrite the objects (default: dry-run report)")]
    pub apply: bool,
    #[arg(long = "field", help = "Limit to one scoped field (repeatable). Default: every scoped field.", action = clap::ArgAction::Append)]
    pub field: Vec<String>,
    #[arg(long = "force", help = "Exit 0 even when values need a human decision")]
    pub force: bool,
}

/// `opentide migrate carbon-black-report`.
#[derive(Debug, Args)]
pub struct MigrateCarbonBlackReportArgs {
    #[arg(
        long = "apply",
        help = "Rewrite the rules and the platform file (default: dry-run report)"
    )]
    pub apply: bool,
}

/// The options `opentide drift` and `opentide drift fix` share: what the
/// comparison reads and where its report goes.
#[derive(Debug, Args)]
pub struct DriftScope {
    #[arg(
        long = "platform",
        help = "Only this platform (repeatable): sentinel, microsoft_defender, splunk, sentinel_one, crowdstrike, harfanglab, carbon_black_cloud, elastic, sysdig, bitdefender, graylog, exabeam, google_secops, datadog",
        action = clap::ArgAction::Append,
        value_name = "PLATFORM",
        value_parser = PlatformName
    )]
    pub platforms: Vec<PlatformValue>,
    #[arg(
        long = "tenant",
        help = "Only this tenant, by name (repeatable)",
        action = clap::ArgAction::Append,
        value_name = "NAME"
    )]
    pub tenants: Vec<String>,
    #[arg(
        long = "strategy",
        help = "Only the tenants that accept this strategy: PREVIEW or RELEASE (repeatable), or all. Default: both",
        action = clap::ArgAction::Append,
        value_name = "STRATEGY"
    )]
    pub strategies: Vec<String>,
    #[arg(
        long = "kind",
        help = "Only this object kind (repeatable); `rule` is the one registered",
        action = clap::ArgAction::Append,
        value_name = "KIND"
    )]
    pub kinds: Vec<String>,
    #[arg(
        long = "format",
        help = "Report format: text, markdown (an issue's body) or json (the report alone)",
        value_name = "FORMAT"
    )]
    pub format: Option<String>,
    #[arg(
        long = "output",
        help = "Write the --format report to this file instead of stdout",
        value_name = "FILE"
    )]
    pub output: Option<String>,
}

/// `opentide backtest` (epic #3632, `specs/backtest.md`).
#[derive(Debug, Args)]
pub struct BacktestArgs {
    #[arg(
        long = "platform",
        help = "Only this platform (repeatable)",
        action = clap::ArgAction::Append,
        value_name = "PLATFORM",
        value_parser = PlatformName
    )]
    pub platforms: Vec<PlatformValue>,
    #[arg(
        long = "tenant",
        help = "Only this tenant, by name (repeatable); never adds one a rule does not deploy to",
        action = clap::ArgAction::Append,
        value_name = "NAME"
    )]
    pub tenants: Vec<String>,
    #[arg(
        long = "changed",
        help = "Measure the rules the change touches against the merge base"
    )]
    pub changed: bool,
    #[arg(long = "all", help = "Measure every rule against its budget")]
    pub all: bool,
    #[arg(
        long = "file",
        help = "Measure the rule in this file (repeatable)",
        action = clap::ArgAction::Append,
        value_name = "FILE"
    )]
    pub files: Vec<String>,
    #[arg(
        long = "uuid",
        help = "Measure the rule with this UUID (repeatable)",
        action = clap::ArgAction::Append,
        value_name = "UUID"
    )]
    pub uuids: Vec<String>,
    #[arg(
        long = "window",
        help = "The window, whole days: 1d to 90d (default: [backtest] window)",
        value_name = "DURATION"
    )]
    pub window: Option<String>,
    #[arg(
        long = "from",
        help = "The window's first day (YYYY-MM-DD, UTC); with --to",
        value_name = "DATE"
    )]
    pub from: Option<String>,
    #[arg(
        long = "to",
        help = "The window's end, exclusive (YYYY-MM-DD, UTC); with --from",
        value_name = "DATE"
    )]
    pub to: Option<String>,
    #[arg(
        long = "phases",
        help = "Replay at this many evenly spaced anchors and gate on the highest (default 1)",
        value_name = "N"
    )]
    pub phases: Option<String>,
    #[arg(
        long = "no-base",
        help = "Do not measure the base version: no max_increase, no grandfathering, no unchanged check"
    )]
    pub no_base: bool,
    #[arg(
        long = "as-deployed",
        help = "Measure each rule where and as its own status deploys it"
    )]
    pub as_deployed: bool,
    #[arg(
        long = "exclusions",
        help = "Count the alerts each exclusion removed: one more measurement for each"
    )]
    pub exclusions: bool,
    #[arg(
        long = "plan",
        help = "Print what would be measured and how, with no tenant, credential or network"
    )]
    pub plan: bool,
    #[arg(
        long = "calibrate",
        help = "Compare deployed, unchanged rules' backtests with the alerts the platform raised: a report, never a gate"
    )]
    pub calibrate: bool,
    #[arg(
        long = "samples",
        help = "Add up to N grouping keys (the noisiest entities) to the JSON and the table",
        value_name = "N"
    )]
    pub samples: Option<String>,
    #[arg(
        long = "format",
        help = "Report format: table, json, markdown or sarif",
        value_name = "FORMAT"
    )]
    pub format: Option<String>,
    #[arg(
        long = "output",
        help = "Write the --format report to this file instead of stdout",
        value_name = "FILE"
    )]
    pub output: Option<String>,
}

/// `opentide exclusions`.
#[derive(Debug, Args)]
pub struct ExclusionsArgs {
    #[command(subcommand)]
    pub command: Option<ExclusionsCommand>,
}

/// The subcommands of `opentide exclusions`.
#[derive(Debug, Subcommand)]
pub enum ExclusionsCommand {
    #[command(
        name = "hygiene",
        about = "Find expired exclusions, re-arm the tenants and clean up the files",
        long_about = "Find expired exclusions, re-arm the tenants and clean up the files\n\nCompares the record of applied exclusions with the entries that apply today,\nand reports the stale rules and tenants, and the entries near or past their\nexpires. --rearm deploys each stale rule to its tenant in the RELEASE\nstrategy; it creates, deletes and promotes nothing. --remove-expired deletes\nthe expired entries from the rule files and exclusions.toml. --forget drops\nfrom the record a target no deploy reaches, after a person removed the\nexclusion on the tenant. Without these it writes nothing. --unused also\nmeasures what each exclusion removed and lists those that removed no alert. Exits 1 when a target is stale or could not be re-armed, and\n2 when it could not judge.",
        after_help = "Examples:\n  $ opentide exclusions hygiene\n  $ opentide --json exclusions hygiene --rearm --format markdown --output exclusions.md\n  $ opentide exclusions hygiene --remove-expired\n  $ opentide exclusions hygiene --unused 30d"
    )]
    Hygiene(ExclusionsHygieneArgs),
    #[command(
        name = "list",
        about = "List every exclusion, what it targets and whether tenants hold it",
        long_about = "List every exclusion, what it targets and whether tenants hold it\n\nEvery entry of the rules' platform blocks and of exclusions.toml: its owner,\ntenants and expires, each rule and platform it targets, and per tenant\nwhether it applies today and what the record of applied exclusions says.\nReads the repository only.",
        after_help = "Examples:\n  $ opentide exclusions list\n  $ opentide exclusions list --expiring 30d\n  $ opentide --json exclusions list --tenant prod"
    )]
    List(ExclusionsListArgs),
    #[command(
        name = "explain",
        about = "Show one rule's exclusions on a tenant and the query deploy would send",
        long_about = "Show one rule's exclusions on a tenant and the query deploy would send\n\nFor each platform of the rule that has the tenant: the base query, each entry\nthat reaches the tenant, and the query compiled with those that apply today,\nby the compiler deploy uses. Reads the repository only. Exits 1 when an entry\nthat applies cannot be compiled.",
        after_help = "Examples:\n  $ opentide exclusions explain 9f3c2a1e-0d4b-4c6e-8a2f-1b7d5e3c9a40 --tenant prod\n  $ opentide --json exclusions explain \"Encoded PowerShell\" --tenant prod"
    )]
    Explain(ExclusionsExplainArgs),
}

/// `opentide exclusions list`.
#[derive(Debug, Args)]
pub struct ExclusionsListArgs {
    #[arg(
        long = "expiring",
        help = "Only live entries whose last day is within this many days, such as 30d",
        value_name = "DAYS",
        value_parser = crate::commands::migrate_exclusions::days
    )]
    pub expiring: Option<i32>,
    #[arg(long = "expired", help = "Only entries past their expires")]
    pub expired: bool,
    #[arg(
        long = "tenant",
        help = "Only entries that reach this tenant",
        value_name = "TENANT"
    )]
    pub tenant: Option<String>,
    #[arg(
        long = "rule",
        help = "Only entries that target this rule (uuid or name)",
        value_name = "RULE"
    )]
    pub rule: Option<String>,
    #[arg(
        long = "owner",
        help = "Only entries of this owner",
        value_name = "OWNER"
    )]
    pub owner: Option<String>,
}

/// `opentide exclusions explain`.
#[derive(Debug, Args)]
pub struct ExclusionsExplainArgs {
    #[arg(help = "The rule's uuid or name", value_name = "RULE")]
    pub rule: String,
    #[arg(
        long = "tenant",
        help = "The tenant to compile for",
        value_name = "TENANT",
        required = true
    )]
    pub tenant: String,
    #[arg(
        long = "platform",
        help = "Only this platform of the rule",
        value_name = "PLATFORM"
    )]
    pub platform: Option<String>,
}

/// `opentide exclusions hygiene`.
#[derive(Debug, Args)]
pub struct ExclusionsHygieneArgs {
    #[arg(
        long = "rearm",
        help = "Deploy every rule whose applied exclusions are stale (RELEASE; no create, delete or promotion)"
    )]
    pub rearm: bool,
    #[arg(
        long = "allow-bulk",
        help = "Let --rearm change more than max_changed_rules rules on a tenant"
    )]
    pub allow_bulk: bool,
    #[arg(
        long = "remove-expired",
        help = "Delete the expired entries from the rule files and exclusions.toml"
    )]
    pub remove_expired: bool,
    #[arg(
        long = "forget",
        help = "Drop from the record the expired entries of a target no deploy reaches, once removed on the tenant (<platform>/<tenant>/<rule uuid>; repeatable)",
        value_name = "TARGET"
    )]
    pub forget: Vec<String>,
    #[arg(
        long = "unused",
        help = "Backtest the deployed rules over this window (1d to 90d) and list the exclusions that removed no alert; reads the tenants",
        value_name = "WINDOW"
    )]
    pub unused: Option<String>,
    #[arg(
        long = "format",
        help = "Report format: text, markdown (an issue's body) or json (the report alone)",
        value_name = "FORMAT"
    )]
    pub format: Option<String>,
    #[arg(
        long = "output",
        help = "Write the --format report to this file instead of stdout",
        value_name = "FILE"
    )]
    pub output: Option<String>,
}

/// `opentide drift`.
#[derive(Debug, Args)]
pub struct DriftArgs {
    #[command(flatten)]
    pub scope: DriftScope,
    #[arg(
        long = "allow-drift",
        help = "Report drift and exit 0 (a tenant that could not be read still exits 1)"
    )]
    pub allow_drift: bool,
    #[command(subcommand)]
    pub command: Option<DriftCommand>,
}

/// The subcommands of `opentide drift`.
#[derive(Debug, Subcommand)]
pub enum DriftCommand {
    #[command(
        name = "fix",
        about = "Resolve what drift found: deploy it back to the tenant, or write it back to the repository",
        long_about = "Resolve what drift found.\n\nRuns the comparison of opentide drift, then resolves each finding in its\ndirection: --to tenant realigns the tenant with the repository through a\nnarrowed opentide deploy of exactly the drifted objects (rules by uuid,\nFalco definitions by key, memberships by the rule's uuid); --to repository\nedits the repository to hold what the tenant holds, for the fields that\nhave a reverse mapping, after opentide validate passes on the edited copy.\nWithout --to, a finding has the direction the drift policy gives it, else\nnone and is only reported. Without --yes it is a dry run: it prints the\nplan and writes nothing. Exits 1 when a finding was left unresolved, a fix\nfailed or an object could not be read, and 2 when the comparison could not\nrun.",
        after_help = "Examples:\n  $ opentide drift fix --to tenant --platform sysdig\n  $ opentide drift fix --to tenant --platform sysdig --yes\n  $ opentide drift fix --to repository --platform splunk --yes\n  $ opentide --json drift fix --only tenant --format markdown --output drift.md"
    )]
    Fix(DriftFixArgs),
}

/// `opentide drift fix`; the comparison's options (`--platform`, `--tenant`,
/// `--strategy`, `--kind`, `--format`, `--output`) are `opentide drift`'s.
#[derive(Debug, Args)]
pub struct DriftFixArgs {
    #[command(flatten)]
    pub scope: DriftScope,
    #[arg(
        long = "to",
        help = "Resolve every finding in this direction, whatever the drift policy says: tenant (a narrowed deploy), repository (a write-back) or report (list, fix nothing)",
        value_name = "DIRECTION",
        value_parser = ["tenant", "repository", "report"]
    )]
    pub to: Option<String>,
    #[arg(
        long = "only",
        help = "Resolve only the findings whose direction is this one; list the others as excluded",
        value_name = "DIRECTION",
        value_parser = ["tenant", "repository"]
    )]
    pub only: Option<String>,
    #[arg(
        long = "delete",
        help = "Allow the deletions the repository did not ask for (removing a block toward the repository)"
    )]
    pub delete: bool,
    #[arg(
        long = "yes",
        help = "Write: without it the run is a dry run that prints the plan and writes nothing"
    )]
    pub yes: bool,
}

/// `opentide doctor`.
#[derive(Debug, Args)]
pub struct DoctorArgs {
    #[arg(
        long = "offline",
        help = "Skip the network checks (PyPI release, proxy reachability)"
    )]
    pub offline: bool,
    #[arg(
        long = "live",
        conflicts_with = "offline",
        help = "Reach each tenant whose credentials are set: sign in, then one read-only request"
    )]
    pub live: bool,
}

/// `opentide setup`.
#[derive(Debug, Args)]
pub struct SetupArgs {
    #[arg(
        long = "path",
        short = 'C',
        help = "Repository path",
        default_value = "."
    )]
    pub path: String,
    #[command(flatten)]
    pub repo: SetupRepoFields,
    #[arg(
        long = "ci",
        help = "CI/CD pipeline to write: github, gitlab, azure or none",
        value_name = "PROVIDER"
    )]
    pub ci: Option<Ci>,
    #[command(flatten)]
    pub pipeline: SetupPipelineFields,
    #[arg(
        long = "vscode-setup",
        help = "Run setup vscode: the extension recommendation and snippets (the opentide VS Code extension is the recommended path)"
    )]
    pub vscode_setup: bool,
    #[arg(long = "mcp", help = "Write MCP configuration for vscode, cursor, claude-code, claude-desktop or generic (repeatable)", action = clap::ArgAction::Append, value_name = "HOST")]
    pub mcp: Vec<Mcp>,
    #[arg(long = "skills", help = "Install agent skills for claude-code, cursor, github-copilot or generic (repeatable)", action = clap::ArgAction::Append, value_name = "TARGET")]
    pub skills: Vec<Skills>,
    #[arg(
        long = "plugin",
        help = "Register the opentidehq/skills Agent Plugin for Claude Code (.claude/settings.json)"
    )]
    pub plugin: bool,
    #[arg(long = "hooks", help = "Validate objects on every commit")]
    pub hooks: bool,
    #[arg(long = "env", help = "Write .env.example and ignore .env")]
    pub env: bool,
    #[arg(
        long = "plan",
        help = "List the files each step would write, and write nothing"
    )]
    pub plan: bool,
    #[arg(long = "yes", short = 'y', help = "Non-interactive mode")]
    pub yes: bool,
    #[command(subcommand)]
    pub command: Option<SetupCommand>,
}

/// The repository's descriptive options, taken by `setup` and `setup repo`.
#[derive(Debug, Args)]
pub struct SetupRepoFields {
    #[arg(long = "name", help = "Repository name, used in the README")]
    pub name: Option<String>,
    #[arg(long = "org", help = "Organisation or team, used in the README")]
    pub org: Option<String>,
    #[arg(
        long = "description",
        help = "One-line description, used in the README"
    )]
    pub description: Option<String>,
    #[arg(long = "platform", help = "Enable a detection platform (repeatable): sentinel, microsoft_defender, splunk, sentinel_one, crowdstrike, harfanglab, carbon_black_cloud, elastic, sysdig, bitdefender, graylog, exabeam, google_secops, datadog", action = clap::ArgAction::Append, value_name = "PLATFORM")]
    pub platform: Vec<Platform>,
}

/// The CI/CD pipeline's options, taken by `setup` and `setup ci`.
#[derive(Debug, Args)]
pub struct SetupPipelineFields {
    #[command(flatten)]
    pub staging: Toggle<Staging>,
    #[command(flatten)]
    pub inflight: Toggle<Inflight>,
    #[command(flatten)]
    pub sharing: Toggle<Sharing>,
    #[command(flatten)]
    pub lint_changed: Toggle<LintChanged>,
    #[command(flatten)]
    pub promotion: Toggle<Promotion>,
    #[arg(
        long = "promotion-target",
        help = "Status deploy promotes rules to. Omit to keep the repository's setting."
    )]
    pub promotion_target: Option<String>,
    #[arg(
        long = "python-version",
        help = "Python version the pipeline installs",
        default_value = "3.12"
    )]
    pub python_version: String,
    #[command(flatten)]
    pub explorer_pages: Toggle<ExplorerPages>,
    #[arg(
        long = "variable-group",
        help = "Azure Pipelines: link this Library variable group in variables: (repeatable; ignored with a warning for github and gitlab)",
        action = clap::ArgAction::Append,
        value_name = "NAME"
    )]
    pub variable_group: Vec<String>,
    #[command(flatten)]
    pub app_token: Toggle<AppToken>,
    #[command(flatten)]
    pub prune: Toggle<Prune>,
    #[command(flatten)]
    pub drift: Toggle<Drift>,
    #[command(flatten)]
    pub backtest: Toggle<Backtest>,
    #[arg(
        long = "drift-strategy",
        value_enum,
        help = "With --drift, the tenants the nightly run compares: RELEASE (production, the default) or PREVIEW (staging, which holds a pull request's preview). One job holds one environment's credentials and one deploy lock, so `all` is refused. Omit to keep what the existing pipeline records",
        value_name = "STRATEGY"
    )]
    pub drift_strategy: Option<DriftStrategy>,
    #[arg(
        long = "drift-platform",
        help = "With --drift, a platform the nightly run reads and maps credentials for (repeatable; default: every enabled platform). Replaces what the existing pipeline records",
        action = clap::ArgAction::Append,
        value_name = "PLATFORM"
    )]
    pub drift_platform: Vec<Platform>,
    #[arg(
        long = "drift-schedule",
        help = "With --drift, the cron (five fields, UTC) the nightly run starts on (default: 17 3 * * *; GitLab keeps it in the pipeline schedule). Omit to keep what the existing pipeline records",
        value_name = "CRON"
    )]
    pub drift_schedule: Option<String>,
    #[command(flatten)]
    pub drift_issue: Toggle<DriftIssue>,
    #[command(flatten)]
    pub drift_fix_pr: Toggle<DriftFixPr>,
    #[command(flatten)]
    pub exclusions: Toggle<Exclusions>,
    #[arg(
        long = "exclusions-schedule",
        help = "With --exclusions, the cron (five fields, UTC) the nightly job starts on (default: 30 0 * * *; GitLab keeps it in the pipeline schedule). Omit to keep what the existing pipeline records",
        value_name = "CRON"
    )]
    pub exclusions_schedule: Option<String>,
    #[command(flatten)]
    pub exclusions_rearm: Toggle<ExclusionsRearm>,
    #[command(flatten)]
    pub exclusions_pr: Toggle<ExclusionsPr>,
    #[command(flatten)]
    pub exclusions_issue: Toggle<ExclusionsIssue>,
    #[arg(
        long = "exclusions-unused",
        help = "With --exclusions, backtest the deployed rules over this window (1d to 90d) each night and list the exclusions that removed no alert in the issue. Omit to keep what the existing pipeline records",
        value_name = "WINDOW"
    )]
    pub exclusions_unused: Option<String>,
    #[arg(
        long = "default-branch",
        help = "Branch that deploys and receives inflight shards (default: origin/HEAD, then the checked-out branch, then init.defaultBranch, then main; GitLab uses $CI_DEFAULT_BRANCH)"
    )]
    pub default_branch: Option<String>,
}

/// `--plan` and `--yes`, as the file-writing `setup` steps take them.
#[derive(Debug, Args)]
pub struct SetupConfirm {
    #[arg(
        long = "plan",
        help = "List the files each step would write, and write nothing"
    )]
    pub plan: bool,
    #[arg(
        long = "yes",
        short = 'y',
        help = "Write without asking for confirmation"
    )]
    pub yes: bool,
}

/// The repository a `setup` step writes to: `--path`, and the positional
/// path it replaces (hidden, deprecated).
#[derive(Debug, Args)]
pub struct SetupTarget {
    #[arg(
        hide = true,
        help = "Repository path (alias for --path)",
        default_value = ".",
        value_name = "path"
    )]
    pub path: String,
    #[arg(
        long = "path",
        short = 'C',
        help = "Repository path",
        default_value = "."
    )]
    pub path_flag: String,
}

/// `opentide setup skills`.
#[derive(Debug, Args)]
pub struct SetupSkillsArgs {
    #[arg(
        long = "path",
        short = 'C',
        help = "Repository path",
        default_value = "."
    )]
    pub path: String,
    #[arg(long = "cursor", help = "Copy the skills to .cursor/skills/")]
    pub cursor: bool,
    #[arg(
        long = "claude-code",
        help = "Write CLAUDE.md and copy the skills to .claude/skills/"
    )]
    pub claude_code: bool,
    #[arg(
        long = "generic",
        help = "Write AGENTS.md for any agent that reads .agents/skills/"
    )]
    pub generic: bool,
    #[arg(
        long = "github-copilot",
        help = "Write .github/copilot-instructions.md, and AGENTS.md as --generic does"
    )]
    pub github_copilot: bool,
    #[arg(long = "install", help = "Skill slug to install (repeatable); default: the rule and engineering skills", action = clap::ArgAction::Append)]
    pub install: Vec<String>,
    #[arg(long = "all", help = "Install every skill in the catalogue")]
    pub all_skills: bool,
    #[arg(
        long = "plugin",
        help = "Register the opentidehq/skills Agent Plugin (skills and MCP server) for Claude Code in .claude/settings.json"
    )]
    pub plugin: bool,
    #[arg(
        long = "name",
        help = "Heading of the agent files; default: the folder name"
    )]
    pub name: Option<String>,
    #[arg(long = "org", help = "Organisation named in the agent files")]
    pub org: Option<String>,
    #[arg(
        long = "description",
        help = "One paragraph under the heading of the agent files"
    )]
    pub description: Option<String>,
    #[arg(
        long = "plan",
        help = "List the files each step would write, and write nothing"
    )]
    pub plan: bool,
    #[arg(long = "yes", short = 'y', help = "Install without asking")]
    pub yes: bool,
    #[command(subcommand)]
    pub command: Option<SetupSkillsCommand>,
}

/// `opentide setup skills show`.
#[derive(Debug, Args)]
pub struct SetupSkillsShowArgs {
    #[arg(help = "Skill slug or name", value_name = "name")]
    pub name: String,
    #[arg(
        long = "path",
        short = 'C',
        help = "Repository path",
        default_value = "."
    )]
    pub path: String,
    #[arg(
        long = "refresh",
        help = "Fetch the catalogue again, not the in-process copy of the last 30s"
    )]
    pub refresh: bool,
}

/// `opentide setup skills discover`.
#[derive(Debug, Args)]
pub struct SetupSkillsDiscoverArgs {
    #[arg(
        hide = true,
        help = "Repository path (alias for --path)",
        default_value = ".",
        value_name = "path"
    )]
    pub path: String,
    #[arg(
        long = "path",
        short = 'C',
        help = "Repository path",
        default_value = "."
    )]
    pub path_flag: String,
    #[arg(
        long = "query",
        short = 'q',
        help = "Keep skills whose name, slug or description holds this text"
    )]
    pub query: Option<String>,
    #[arg(
        long = "installed",
        help = "Keep only the skills installed in .agents/skills/"
    )]
    pub installed: bool,
    #[arg(
        long = "refresh",
        help = "Fetch the catalogue again, not the in-process copy of the last 30s"
    )]
    pub refresh: bool,
}

/// `opentide setup vscode`.
#[derive(Debug, Args)]
pub struct SetupVscodeArgs {
    #[command(flatten)]
    pub target: SetupTarget,
    #[arg(
        long = "settings",
        help = "Recommend the opentide extension in .vscode/extensions.json, and remove opentide's yaml.schemas from .vscode/settings.json"
    )]
    pub settings: bool,
    #[arg(long = "snippets", help = "Write object template snippets")]
    pub snippets: bool,
    #[arg(long = "no-merge", help = "Replace extensions.json instead of merging")]
    pub no_merge: bool,
    #[arg(long = "no-generate", help = "Do not run opentide generate first")]
    pub no_generate: bool,
    #[arg(
        long = "mcp",
        help = "Also write .vscode/mcp.json (same as setup mcp --vscode)"
    )]
    pub mcp: bool,
    #[arg(
        long = "yes",
        short = 'y',
        help = "Accepted for symmetry with other setup subcommands; this command never prompts"
    )]
    pub yes: bool,
    #[arg(
        long = "plan",
        help = "List the files each step would write, and write nothing"
    )]
    pub plan: bool,
}

/// `opentide setup mcp`.
#[derive(Debug, Args)]
pub struct SetupMcpArgs {
    #[command(flatten)]
    pub target: SetupTarget,
    #[arg(long = "vscode", help = "Configure VS Code (.vscode/mcp.json)")]
    pub vscode: bool,
    #[arg(long = "cursor", help = "Configure Cursor (.cursor/mcp.json)")]
    pub cursor: bool,
    #[arg(long = "claude-code", help = "Configure Claude Code (.mcp.json)")]
    pub claude_code: bool,
    #[arg(
        long = "claude-desktop",
        help = "Configure Claude Desktop (its claude_desktop_config.json, outside the repository)"
    )]
    pub claude_desktop: bool,
    #[arg(long = "generic", help = "Configure any MCP host (opentide.mcp.json)")]
    pub generic: bool,
    #[command(flatten)]
    pub confirm: SetupConfirm,
}

/// `opentide setup hooks`.
#[derive(Debug, Args)]
pub struct SetupHooksArgs {
    #[command(flatten)]
    pub target: SetupTarget,
    #[command(flatten)]
    pub install: Toggle<Install>,
    #[command(flatten)]
    pub confirm: SetupConfirm,
}

/// `opentide setup env`.
#[derive(Debug, Args)]
pub struct SetupEnvArgs {
    #[command(flatten)]
    pub target: SetupTarget,
    #[command(flatten)]
    pub confirm: SetupConfirm,
}

/// `opentide setup ci`.
#[derive(Debug, Args)]
pub struct SetupCiArgs {
    #[arg(
        help = "github, gitlab, or azure",
        ignore_case = true,
        value_name = "ci_platform"
    )]
    pub ci_platform: CiPlatform,
    #[arg(
        long = "path",
        short = 'C',
        help = "Repository path",
        default_value = "."
    )]
    pub path: String,
    #[command(flatten)]
    pub pipeline: SetupPipelineFields,
    #[arg(
        long = "stdout",
        help = "Print the generated pipeline to stdout and write nothing (to diff it against an adapted one; not with --json or --plan)"
    )]
    pub stdout: bool,
    #[command(flatten)]
    pub confirm: SetupConfirm,
}

/// `opentide setup platforms`.
#[derive(Debug, Args)]
pub struct SetupPlatformsArgs {
    #[command(flatten)]
    pub target: SetupTarget,
    #[arg(long = "sentinel", help = "Enable Microsoft Sentinel")]
    pub sentinel: bool,
    #[arg(long = "microsoft-defender", help = "Enable Microsoft Defender")]
    pub microsoft_defender: bool,
    #[arg(long = "splunk", help = "Enable Splunk Enterprise Security")]
    pub splunk: bool,
    #[arg(long = "sentinel-one", help = "Enable SentinelOne")]
    pub sentinel_one: bool,
    #[arg(long = "crowdstrike", help = "Enable CrowdStrike Falcon")]
    pub crowdstrike: bool,
    #[arg(long = "harfanglab", help = "Enable HarfangLab")]
    pub harfanglab: bool,
    #[arg(long = "carbon-black-cloud", help = "Enable Carbon Black Cloud")]
    pub carbon_black_cloud: bool,
    #[arg(long = "elastic", help = "Enable Elastic Security")]
    pub elastic: bool,
    #[arg(long = "sysdig", help = "Enable Sysdig Secure (Falco)")]
    pub sysdig: bool,
    #[arg(long = "bitdefender", help = "Enable Bitdefender GravityZone")]
    pub bitdefender: bool,
    #[arg(long = "graylog", help = "Enable Graylog")]
    pub graylog: bool,
    #[arg(long = "exabeam", help = "Enable Exabeam New-Scale SIEM")]
    pub exabeam: bool,
    #[arg(
        long = "google-secops",
        help = "Enable Google Security Operations (YARA-L)"
    )]
    pub google_secops: bool,
    #[arg(long = "datadog", help = "Enable Datadog Cloud SIEM")]
    pub datadog: bool,
    #[command(flatten)]
    pub confirm: SetupConfirm,
}

/// `opentide setup repo`.
#[derive(Debug, Args)]
pub struct SetupRepoArgs {
    #[command(flatten)]
    pub target: SetupTarget,
    #[command(flatten)]
    pub repo: SetupRepoFields,
    #[command(flatten)]
    pub confirm: SetupConfirm,
}

/// `opentide share`.
#[derive(Debug, Args)]
pub struct ShareArgs {
    #[command(flatten)]
    pub push: SharePushArgs,
    #[command(subcommand)]
    pub command: Option<ShareCommand>,
}

/// The objects a `share` command selects: the destinations, and what to
/// limit the run to.
#[derive(Clone, Debug, Args)]
pub struct ShareSelection {
    #[arg(long = "target", help = "Destination block name. Repeatable.", action = clap::ArgAction::Append)]
    pub target: Vec<String>,
    #[arg(long = "uuid", help = "Limit to these object UUIDs.", action = clap::ArgAction::Append)]
    pub uuid: Vec<String>,
    #[arg(long = "type", help = "Limit to threat, objective, or rule.", action = clap::ArgAction::Append)]
    pub object_type: Vec<String>,
    #[arg(long = "file", help = "Limit to these object files.", action = clap::ArgAction::Append)]
    pub file: Vec<String>,
}

/// `--workers`, as `share push`, `preview` and `retract` take it.
#[derive(Clone, Debug, Args)]
pub struct ShareWorkers {
    #[arg(
        long = "workers",
        help = "Parallel object workers for one destination.",
        default_value = "1"
    )]
    pub workers: i64,
}

/// `opentide share targets`.
#[derive(Debug, Args)]
pub struct ShareTargetsArgs {}

/// `opentide share retract`.
#[derive(Debug, Args)]
pub struct ShareRetractArgs {
    #[command(flatten)]
    pub selection: ShareSelection,
    #[arg(
        long = "delete",
        help = "Delete the remote event instead of unpublishing it."
    )]
    pub delete: bool,
    #[arg(long = "yes", help = "Confirm --delete.")]
    pub yes: bool,
    #[command(flatten)]
    pub workers: ShareWorkers,
}

/// `opentide share status`.
#[derive(Debug, Args)]
pub struct ShareStatusArgs {
    #[command(flatten)]
    pub selection: ShareSelection,
}

/// `opentide share preview`.
#[derive(Debug, Args)]
pub struct SharePreviewArgs {
    #[command(flatten)]
    pub selection: ShareSelection,
    #[command(flatten)]
    pub workers: ShareWorkers,
}

/// `opentide share push`, and the options `opentide share` takes for it.
#[derive(Clone, Debug, Args)]
pub struct SharePushArgs {
    #[command(flatten)]
    pub selection: ShareSelection,
    #[arg(
        long = "dry-run",
        help = "Resolve the run locally and make no request."
    )]
    pub dry_run: bool,
    #[command(flatten)]
    pub publish: Toggle<Publish>,
    #[command(flatten)]
    pub workers: ShareWorkers,
    #[arg(
        long = "changed",
        help = "Share only objects the default-branch CI diff changed."
    )]
    pub changed: bool,
    #[arg(
        long = "since",
        help = "With --changed: diff from this commit SHA or ref to HEAD.",
        value_name = "COMMIT"
    )]
    pub since: Option<String>,
}

/// `opentide deploy`.
#[derive(Debug, Args)]
pub struct DeployArgs {
    #[arg(
        long = "platform",
        help = "Detection platform: sentinel, microsoft_defender, splunk, sentinel_one, crowdstrike, harfanglab, carbon_black_cloud, elastic, sysdig, bitdefender, graylog, exabeam, google_secops, datadog",
        value_name = "PLATFORM",
        value_parser = PlatformName
    )]
    pub platform: Option<PlatformValue>,
    #[arg(long = "strategy", help = "Status strategy this run deploys (repeatable). PREVIEW: rules whose status maps to PREVIEW or UNIVERSAL. RELEASE: rules whose status maps to RELEASE or UNIVERSAL, and disables or deletes those mapping to DISABLEMENT or DELETION. Each rule goes to the tenants whose 'strategies' accept the run's strategy. Status names such as STAGING or PRODUCTION are not strategies", action = clap::ArgAction::Append)]
    pub strategy: Vec<String>,
    #[arg(
        long = "all",
        help = "Read every rule file, not only those the run changed (the pull or merge request, the push, or outside CI the last commit)"
    )]
    pub all_files: bool,
    #[arg(long = "uuid", help = "Read this rule (metadata.uuid) instead of the changed ones (repeatable). Cannot be combined with --all", action = clap::ArgAction::Append)]
    pub uuids: Vec<String>,
    #[arg(long = "file", help = "Read this rule file, matched as by 'opentide validate --file', instead of the changed ones (repeatable). Cannot be combined with --all", action = clap::ArgAction::Append)]
    pub files: Vec<String>,
    #[arg(long = "plan", hide = true, help = "Removed in 0.17.0; use --strategy")]
    pub plan: Option<String>,
    #[arg(
        long = "wide",
        help = "Deploy the rule files read whatever their status strategy, INERT included"
    )]
    pub wide: bool,
    #[arg(
        long = "dry-run",
        help = "Print the plan and compile each rule; send nothing"
    )]
    pub dry_run: bool,
    #[command(flatten)]
    pub keep_deprecated: Toggle<KeepDeprecated>,
    #[command(flatten)]
    pub verify: Toggle<Verify>,
    #[arg(
        long = "strict",
        help = "Fail the run (exit 1) when a written rule is unverified or could not be read back: deploy_unverified, verify_unreadable. Without it they are warnings"
    )]
    pub strict: bool,
    #[arg(
        long = "skip-promotion",
        help = "Skip the status promotion of a RELEASE run on a push to the default branch"
    )]
    pub skip_promotion: bool,
    #[arg(
        long = "skip-unconfigured",
        help = "Exit 0 when every platform with rules to deploy has no [[tenants]] block"
    )]
    pub skip_unconfigured: bool,
    #[arg(
        long = "persist-state-externally",
        help = "In a CI run other than a RELEASE run on a push, write .opentide/states/deployment/ rather than the inflight id record, and allow the creates refused as deployment_state_unpersisted (a platform plugin's rules); this pipeline must commit .opentide/states/ itself"
    )]
    pub persist_state_externally: bool,
    #[arg(
        long = "change-states",
        value_name = "FILE",
        help = "A JSON file of what the forge says of each pull or merge request, {\"github\": {\"41\": \"merged\"}}: merged (into the default branch), open or closed. A RELEASE run on a push reads it to fold the inflight id records; the generated CI jobs write it. Without it, a change counts as merged only when the rule's version says so, and never displaces"
    )]
    pub change_states: Option<String>,
    #[arg(
        long = "allow-bulk",
        help = "Deploy even when a tenant would have more rules changed than max_changed_rules allows ([deployment] in deployment.toml, 50 by default). Also set by OPENTIDE_ALLOW_BULK=1. --all is exempt, but not its --prune retirements"
    )]
    pub allow_bulk: bool,
    #[arg(
        long = "prune",
        help = "With --strategy RELEASE: retire (delete) the rules deployed earlier whose rule file is gone, or no longer selects a tenant they were deployed to: those the run's diff deleted or changed, or with --all those deployment state records. Without it, deploy only warns about them"
    )]
    pub prune: bool,
    #[arg(
        long = "retire-definitions",
        help = "With --strategy RELEASE and no --uuid or --file: also delete the Falco macros and lists (bases) that left the [[macros]] and [[lists]] of platforms/sysdig.toml, and the Splunk search macros that left the [[macros]] of platforms/splunk.toml, once their checks hold on the tenant: a committed snapshot, no failed rule, and nothing that names or calls them. Without it they are only reported retirable"
    )]
    pub retire_definitions: bool,
    #[command(subcommand)]
    pub command: Option<DeployCommand>,
}

/// `opentide deploy metadata`.
#[derive(Debug, Args)]
pub struct DeployMetadataArgs {
    #[arg(
        long = "platform",
        help = "Detection platform: sentinel, microsoft_defender, splunk, sentinel_one, crowdstrike, harfanglab, carbon_black_cloud, elastic, sysdig, bitdefender, graylog, exabeam, google_secops, datadog",
        value_name = "PLATFORM"
    )]
    pub platform: Platform,
}

/// `opentide deploy replay-state`.
#[derive(Debug, Args)]
pub struct DeployReplayStateArgs {
    #[arg(
        help = "Commit whose deployment-state changes to replay",
        value_name = "state_commit"
    )]
    pub state_commit: String,
}

/// `opentide deploy migrate-state`.
#[derive(Debug, Args)]
pub struct DeployMigrateStateArgs {}

/// `opentide deploy retire-staging`.
#[derive(Debug, Args)]
pub struct DeployRetireStagingArgs {
    #[arg(
        long = "closed-unmerged",
        help = "Number of a pull or merge request that closed without merging (repeatable)",
        value_name = "NUMBER"
    )]
    pub closed_unmerged: Vec<u64>,
    #[arg(
        long = "forge",
        help = "Forge the --closed-unmerged numbers belong to: github, gitlab or azure (default: the CI's)",
        value_name = "FORGE",
        value_parser = ["github", "gitlab", "azure"]
    )]
    pub forge: Option<String>,
    #[arg(
        long = "change-states",
        help = "JSON file of the forge's answers ({\"github\": {\"41\": \"merged|open|closed\"}}); only closed counts, as --closed-unmerged",
        value_name = "FILE"
    )]
    pub change_states: Option<String>,
}

/// `opentide deploy change-states`.
#[derive(Debug, Args)]
pub struct DeployChangeStatesArgs {
    #[arg(
        long = "output",
        help = "File to write the forge's answers to, for --change-states (removed when the forge cannot be asked)",
        value_name = "FILE"
    )]
    pub output: String,
    #[arg(
        long = "forge",
        help = "Forge to ask: github, gitlab or azure (default: the CI's)",
        value_name = "FORGE",
        value_parser = ["github", "gitlab", "azure"]
    )]
    pub forge: Option<String>,
}

/// `opentide rules`.
#[derive(Debug, Args)]
pub struct RulesArgs {
    #[command(subcommand)]
    pub command: Option<RulesCommand>,
}

/// `opentide sync`.
#[derive(Debug, Args)]
pub struct SyncArgs {
    #[command(subcommand)]
    pub command: Option<SyncCommand>,
}

/// The subcommands of `opentide sync`.
#[derive(Debug, Subcommand)]
pub enum SyncCommand {
    #[command(
        name = "sysdig",
        about = "Write each Sysdig tenant's policies, macros, lists and rule names into the workspace",
        long_about = "Write each Sysdig tenant's policies, macros, lists and rule names into the workspace\n\nReads each Sysdig Secure tenant with GET requests only and writes its snapshot\nto .opentide/catalogs/sysdig/<tenant>/: policies.json, macros.json, lists.json,\nrules.json and meta.json, sorted, so a sync shows what changed on the tenant as\na git diff. A file is written only when it changes. --check writes nothing and\nexits 1 when the snapshot differs from the tenant.",
        after_help = "Examples:\n  $ opentide sync sysdig\n  $ opentide sync sysdig --tenant prod\n  $ opentide --json sync sysdig --check"
    )]
    Sysdig(SyncSysdigArgs),
    #[command(
        name = "splunk",
        about = "Write each Splunk tenant's search macros into the workspace",
        long_about = "Write each Splunk tenant's search macros into the workspace\n\nReads each Splunk tenant's macros.conf stanzas (every app, with one GET) and\nwrites its snapshot to .opentide/catalogs/splunk/<tenant>/: macros.json and\nmeta.json, sorted, so a sync shows what changed on the tenant as a git diff.\nValidation resolves a rule's macro calls against it, and deploy reads it\nbefore it retires a macro. A file is written only when it changes. --check\nwrites nothing and exits 1 when the snapshot differs from the tenant.",
        after_help = "Examples:\n  $ opentide sync splunk\n  $ opentide sync splunk --tenant prod\n  $ opentide --json sync splunk --check"
    )]
    Splunk(SyncSplunkArgs),
}

/// `opentide sync splunk`.
#[derive(Debug, Args)]
pub struct SyncSplunkArgs {
    #[arg(
        long = "tenant",
        help = "Tenant to sync (repeatable; default: every Splunk tenant)",
        action = clap::ArgAction::Append,
        value_name = "NAME"
    )]
    pub tenant: Vec<String>,
    #[arg(
        long = "check",
        help = "Write nothing; exit 1 when the snapshot differs from the tenant"
    )]
    pub check: bool,
}

/// `opentide sync sysdig`.
#[derive(Debug, Args)]
pub struct SyncSysdigArgs {
    #[arg(
        long = "tenant",
        help = "Tenant to sync (repeatable; default: every Sysdig tenant)",
        action = clap::ArgAction::Append,
        value_name = "NAME"
    )]
    pub tenant: Vec<String>,
    #[arg(
        long = "check",
        help = "Write nothing; exit 1 when the snapshot differs from the tenant"
    )]
    pub check: bool,
}

/// `opentide rules unreviewed`.
#[derive(Debug, Args)]
pub struct RulesUnreviewedArgs {
    #[arg(
        long = "older-than",
        help = "Positive review window (90d, 12h, 30m). A review equal to T-W is fresh.",
        default_value = "90d"
    )]
    pub older_than: String,
}

/// `opentide generate`.
#[derive(Debug, Args)]
pub struct GenerateArgs {
    #[command(subcommand)]
    pub command: Option<GenerateCommand>,
    /// The phases named as words (`generate schemas templates`), in the
    /// order given; none runs the whole pipeline. An unknown one is refused
    /// by the run, which lists the phases.
    #[arg(
        value_name = "PHASE",
        help = "Phases to run, in the order given: schemas, templates, vocabs, snippets. \
                None runs the whole pipeline."
    )]
    pub phases: Vec<String>,
}

/// `opentide generate inflight`.
#[derive(Debug, Args)]
pub struct GenerateInflightArgs {
    #[command(subcommand)]
    pub command: Option<GenerateInflightCommand>,
}

/// `opentide generate inflight prune`.
#[derive(Debug, Args)]
pub struct GenerateInflightPruneArgs {}

/// `opentide generate extract`.
#[derive(Debug, Args)]
pub struct GenerateExtractArgs {
    #[command(subcommand)]
    pub command: Option<GenerateExtractCommand>,
}

/// `opentide generate extract elastic`.
#[derive(Debug, Args)]
pub struct GenerateExtractElasticArgs {
    #[arg(long = "space", help = "Kibana space ID", default_value = "default")]
    pub space: String,
    #[command(flatten)]
    pub include_prebuilt: Toggle<IncludePrebuilt>,
}

/// `opentide generate extract defender`.
#[derive(Debug, Args)]
pub struct GenerateExtractDefenderArgs {}

/// `opentide generate extract sentinel`.
#[derive(Debug, Args)]
pub struct GenerateExtractSentinelArgs {}

/// `opentide generate exports`.
#[derive(Debug, Args)]
pub struct GenerateExportsArgs {
    #[command(subcommand)]
    pub command: Option<GenerateExportsCommand>,
}

/// `opentide generate exports revisions`.
#[derive(Debug, Args)]
pub struct GenerateExportsRevisionsArgs {}

/// `opentide generate exports objects`.
#[derive(Debug, Args)]
pub struct GenerateExportsObjectsArgs {}

/// `opentide generate exports navigator`.
#[derive(Debug, Args)]
pub struct GenerateExportsNavigatorArgs {}

// The options `generate docs` and each of its subcommands share, flattened
// into every one of them (a plain comment: a doc comment would become the
// command's `about`).
#[derive(Debug, Args)]
pub struct DocsPages {
    #[arg(
        long = "output",
        help = "Write the pages here instead of the configured docs folder"
    )]
    pub output: Option<String>,
    #[arg(
        long = "flavor",
        help = "Markdown flavour: github, gitlab, azure_devops or generic"
    )]
    pub flavor: Option<String>,
}

/// `opentide generate docs`.
#[derive(Debug, Args)]
pub struct GenerateDocsArgs {
    #[command(flatten)]
    pub pages: DocsPages,
    #[arg(
        long = "rules",
        help = "Only rule pages; combine with --threats, --objectives"
    )]
    pub rules: bool,
    #[arg(
        long = "threats",
        help = "Only threat pages; combine with --rules, --objectives"
    )]
    pub threats: bool,
    #[arg(
        long = "objectives",
        help = "Only objective pages; combine with --rules, --threats"
    )]
    pub objectives: bool,
    #[arg(
        long = "changed",
        help = "Regenerate only the pages of objects git reports as changed"
    )]
    pub changed: bool,
    #[command(subcommand)]
    pub command: Option<GenerateDocsCommand>,
}

/// `opentide generate docs index`.
#[derive(Debug, Args)]
pub struct GenerateDocsIndexArgs {
    #[command(flatten)]
    pub pages: DocsPages,
}

/// `opentide generate docs threats`.
#[derive(Debug, Args)]
pub struct GenerateDocsThreatsArgs {
    #[command(flatten)]
    pub pages: DocsPages,
}

/// `opentide generate docs objectives`.
#[derive(Debug, Args)]
pub struct GenerateDocsObjectivesArgs {
    #[command(flatten)]
    pub pages: DocsPages,
}

/// `opentide generate docs rules`.
#[derive(Debug, Args)]
pub struct GenerateDocsRulesArgs {
    #[command(flatten)]
    pub pages: DocsPages,
}

/// `opentide generate explorer`.
#[derive(Debug, Args)]
pub struct GenerateExplorerArgs {
    #[arg(
        long = "include-visibility",
        help = "Also write explorer.visibility.json: the log sources visibility.toml declares and the rules that use them. Off by default: it shows what you cannot see. A run without it removes the file"
    )]
    pub include_visibility: bool,
    #[arg(
        long = "visibility-tlp",
        help = "The TLP the explorer shows on the Visibility view: clear, green, amber, amber+strict or red",
        default_value = "amber"
    )]
    pub visibility_tlp: String,
}

/// `opentide new`.
#[derive(Debug, Args)]
pub struct NewArgs {
    #[command(subcommand)]
    pub command: Option<NewCommand>,
}

/// `opentide new rule`.
#[derive(Debug, Args)]
pub struct NewRuleArgs {
    #[arg(long = "name", help = "Object name; the filename is its slug")]
    pub name: Option<String>,
    #[arg(long = "platform", help = "Add a configuration block for this platform (repeatable): sentinel, microsoft_defender, splunk, sentinel_one, crowdstrike, harfanglab, carbon_black_cloud, elastic, sysdig, bitdefender, graylog, exabeam, google_secops, datadog", action = clap::ArgAction::Append, value_name = "PLATFORM")]
    pub platform: Vec<Platform>,
    #[arg(
        long = "objective",
        help = "UUID of the objective or signal this rule implements (detection_model)"
    )]
    pub objective: Option<String>,
    #[arg(
        long = "path",
        help = "File to write, or a folder to write it in (default: the family's objects folder)"
    )]
    pub path: Option<String>,
}

/// `opentide new objective`.
#[derive(Debug, Args)]
pub struct NewObjectiveArgs {
    #[arg(long = "name", help = "Object name; the filename is its slug")]
    pub name: Option<String>,
    #[arg(long = "threat", help = "UUID of a threat this objective addresses (repeatable)", action = clap::ArgAction::Append)]
    pub threat: Vec<String>,
    #[arg(
        long = "path",
        help = "File to write, or a folder to write it in (default: the family's objects folder)"
    )]
    pub path: Option<String>,
}

/// `opentide new threat`.
#[derive(Debug, Args)]
pub struct NewThreatArgs {
    #[arg(long = "name", help = "Object name; the filename is its slug")]
    pub name: Option<String>,
    #[arg(
        long = "path",
        help = "File to write, or a folder to write it in (default: the family's objects folder)"
    )]
    pub path: Option<String>,
}

/// `opentide info`.
#[derive(Debug, Args)]
pub struct InfoArgs {
    #[arg(
        long = "platform",
        help = "Detection platform: sentinel, microsoft_defender, splunk, sentinel_one, crowdstrike, harfanglab, carbon_black_cloud, elastic, sysdig, bitdefender, graylog, exabeam, google_secops, datadog",
        value_name = "PLATFORM"
    )]
    pub platform: Option<Platform>,
    // Checked by the command, with its own message: `tree_meta::CHOICES`
    // gives the catalogue its choices.
    #[arg(value_name = "section")]
    pub section: Option<String>,
    #[arg(
        help = "Vocabulary to inspect, with the vocab section (e.g. surface)",
        value_name = "name"
    )]
    pub name: Option<String>,
    #[arg(
        long = "technique",
        help = "ATT&CK technique ID for the coverage section (T1059)"
    )]
    pub technique: Option<String>,
    #[arg(long = "strict", help = "Exit non-zero when any object failed to load")]
    pub strict: bool,
}

/// `opentide lint`.
#[derive(Debug, Args)]
pub struct LintArgs {
    #[arg(long = "fix", help = "Apply safe filename renames")]
    pub fix: bool,
    #[arg(
        long = "strict",
        help = "Exit non-zero when errors or warnings are left (CI gate). Advisories and notes never fail it"
    )]
    pub strict: bool,
    #[arg(long = "check", help = "Limit to one check: filenames, metadata, recommended, placeholders, queries or rules (repeatable). Runs it even when lint.toml disables it", action = clap::ArgAction::Append, value_name = "CHECK")]
    pub check: Vec<Check2>,
    #[arg(
        long = "changed",
        help = "Lint only the object files this run changed: the pull or merge request, the push, or outside CI the last commit (the diff deploy reads)"
    )]
    pub changed: bool,
    #[arg(long = "file", help = "Lint only this object file (repeatable)", action = clap::ArgAction::Append)]
    pub file: Vec<String>,
    #[arg(
        long = "plan",
        help = "Lint nothing: print the level of each lint on this object file, and the lint.toml setting it comes from",
        value_name = "FILE",
        conflicts_with_all = ["fix", "strict", "check", "changed", "file", "report_format", "output"]
    )]
    pub plan: Option<String>,
    #[arg(
        long = "format",
        help = "text: code frames. sarif: SARIF 2.1.0 for code scanning. codequality: GitLab Code Quality (Code Climate JSON). A report goes to --output, or to stdout instead of the text",
        default_value = "text"
    )]
    pub report_format: ReportFormat,
    #[arg(
        long = "output",
        help = "Write the --format report to this file and print the usual text output too"
    )]
    pub output: Option<std::path::PathBuf>,
}

/// `opentide query`.
#[derive(Debug, Args)]
pub struct QueryArgs {
    #[arg(
        help = "The query, in the platform's language. '-' reads it from stdin",
        value_name = "query"
    )]
    pub query: Option<String>,
    #[arg(
        long = "platform",
        help = "Detection platform: sentinel, microsoft_defender, splunk, sentinel_one, crowdstrike, harfanglab, carbon_black_cloud, elastic, sysdig, bitdefender, graylog, exabeam, google_secops, datadog",
        value_name = "PLATFORM",
        value_parser = PlatformName
    )]
    pub platform: PlatformValue,
    #[arg(long = "tenant", help = "Run on this tenant (repeatable), or 'all'. Default: the only tenant configured", action = clap::ArgAction::Append)]
    pub tenant: Vec<String>,
    #[arg(
        long = "rule",
        help = "Run the query this rule (by UUID) deploys to the platform"
    )]
    pub rule: Option<String>,
    #[arg(long = "file", help = "Run the query of the rule in this file")]
    pub file: Option<String>,
    #[arg(long = "query-file", help = "Read the query from this file")]
    pub query_file: Option<String>,
    #[arg(
        long = "since",
        help = "Look back this far from --to or now: 15m, 24h, 7d, PT1H. Default: 24h"
    )]
    pub since: Option<String>,
    #[arg(
        long = "from",
        help = "Start of the window: ISO-8601 (UTC unless it names an offset), or relative to now (now-7d, now-15m)"
    )]
    pub start: Option<String>,
    #[arg(
        long = "to",
        help = "End of the window: ISO-8601, now, or relative to now (now-1h). Default: now"
    )]
    pub end: Option<String>,
    #[arg(
        long = "limit",
        help = "Rows per tenant, at most 5000",
        default_value = "100"
    )]
    pub limit: i64,
    #[arg(
        long = "language",
        help = "Elastic only: esql (default), eql, lucene or kuery"
    )]
    pub language: Option<String>,
    #[arg(long = "index", help = "Elastic index pattern, CrowdStrike repository, Graylog stream alias or Datadog log index (repeatable)", action = clap::ArgAction::Append)]
    pub index: Vec<String>,
    #[arg(
        long = "timeout",
        help = "Seconds to wait for a search to finish",
        default_value = "120.0"
    )]
    pub timeout: f64,
    #[arg(long = "columns", help = "Comma-separated columns the table shows")]
    pub columns: Option<String>,
    #[arg(
        long = "format",
        help = "table, jsonl or csv (--json prints the envelope)",
        default_value = "table"
    )]
    pub row_format: RowFormat,
}

/// `opentide validate`.
#[derive(Debug, Args)]
pub struct ValidateArgs {
    #[arg(
        long = "check",
        help = "Run one check only: id-uniqueness, uuid-format, schema, cve, sharing-config, configuration, queries",
        value_name = "CHECK"
    )]
    pub check: Option<Check>,
    #[command(flatten)]
    pub select: QuerySelect,
    #[arg(long = "type", help = "Validate only this type: rule, threat or objective (repeatable)", value_parser = CommandChecked(&["rule", "threat", "objective"]), action = clap::ArgAction::Append)]
    pub object_type: Vec<String>,
    #[command(flatten)]
    pub strictness: QueryStrictness,
    #[arg(
        long = "allow-empty",
        help = "With --strict: pass a full run that finds no detection objects (the commit hook setup writes passes it)"
    )]
    pub allow_empty: bool,
    #[arg(
        long = "fix",
        help = "Apply every safe fix (vocabulary typos), then validate again"
    )]
    pub fix: bool,
    #[arg(
        long = "dry-run",
        help = "With --fix: print the edits as a diff and change nothing"
    )]
    pub dry_run: bool,
    #[arg(
        long = "watch",
        help = "Validate again each time an object file changes; Ctrl-C stops"
    )]
    pub watch: bool,
    #[arg(
        long = "format",
        help = "text: code frames. sarif: SARIF 2.1.0 for code scanning. codequality: GitLab Code Quality (Code Climate JSON). A report goes to --output, or to stdout instead of the text",
        default_value = "text"
    )]
    pub report_format: ReportFormat,
    #[arg(
        long = "output",
        help = "Write the --format report to this file and print the usual text output too"
    )]
    pub output: Option<std::path::PathBuf>,
    #[command(subcommand)]
    pub command: Option<ValidateCommand>,
}

/// `validate query --platform`'s help, from the platform table
/// (`opentide_schema::platforms`): the platforms the engine parses offline
/// and those `--live` checks on a tenant, each in the table's order. A platform row
/// changes both.
#[must_use]
pub fn validate_query_platform_help() -> String {
    use opentide_schema::platforms::ids_where;
    format!(
        "Check this platform's queries. Offline, default every platform the engine parses: \
         {}. --live needs one of: {}",
        ids_where(|platform| platform.offline().is_some()).join(", "),
        ids_where(|platform| platform.live_check).join(", ")
    )
}

/// The query file suffixes in the order `validate query --file`'s help
/// names them (0.28.1's, then the ones added since, in the order they came;
/// one that is missing here comes last, in the platform table's order).
const SUFFIX_ORDER: [&str; 16] = [
    "kql", "spl", "esql", "eql", "kuery", "lucene", "falco", "yar", "yara", "yaral", "yl2", "cql",
    "s1ql", "exabeam", "datadog", "sigma",
];

/// `validate query --file`'s help, with every query file suffix of the
/// platform table (`query_file_suffixes`).
#[must_use]
pub fn validate_query_file_help() -> String {
    let mut suffixes = opentide_schema::platforms::query_file_suffixes();
    suffixes.sort_by_key(|suffix| {
        SUFFIX_ORDER
            .iter()
            .position(|known| known == suffix)
            .unwrap_or(SUFFIX_ORDER.len())
    });
    let listed: Vec<String> = suffixes.iter().map(|suffix| format!(".{suffix}")).collect();
    format!(
        "Check only this rule file, or this query file ({}) offline (repeatable)",
        listed.join(", ")
    )
}

/// `--file` and `--uuid`, which `validate` and `validate query` both take;
/// `validate query` words them for rules and queries (`ValidateCommand`).
#[derive(Debug, Args)]
pub struct QuerySelect {
    #[arg(long = "file", help = "Validate only this file (repeatable)", action = clap::ArgAction::Append)]
    pub file: Vec<String>,
    #[arg(long = "uuid", help = "Validate only the object with this UUID (repeatable)", action = clap::ArgAction::Append)]
    pub uuid: Vec<String>,
}

/// `--strict` and `--queries`, which `validate` and `validate query` both
/// take; `validate query` words `--queries` for what it checks.
#[derive(Debug, Args)]
pub struct QueryStrictness {
    #[arg(long = "strict", help = "Fail on warnings too")]
    pub strict: bool,
    #[arg(
        long = "queries",
        help = "How a query the platform would reject is reported: error (the default), warn (passes unless --strict) or off (queries are not checked)",
        value_name = "error|warn|off"
    )]
    pub queries: Option<Queries>,
}

/// `opentide validate query`.
#[derive(Debug, Args)]
pub struct ValidateQueryArgs {
    #[arg(
        long = "platform",
        help = validate_query_platform_help(),
        value_name = "PLATFORM",
        value_parser = PlatformName
    )]
    pub platform: Option<PlatformValue>,
    #[arg(long = "strategy", help = "Check only rules a run with this strategy deploys (repeatable), on the tenants that accept it. Default: PREVIEW and RELEASE", action = clap::ArgAction::Append)]
    pub strategy: Vec<String>,
    #[arg(long = "plan", hide = true, help = "Removed in 0.17.0; use --strategy")]
    pub plan: Option<String>,
    #[arg(
        long = "wide",
        help = "Check every status strategy but DISABLEMENT and DELETION (--live)"
    )]
    pub wide: bool,
    #[arg(
        long = "live",
        help = "Check the queries on the platform's tenants (needs credentials)"
    )]
    pub live: bool,
    #[arg(
        long = "changed",
        help = "Check only the rule files this run changed: the pull or merge request, the push, or outside CI the last commit (the files deploy reads)"
    )]
    pub changed: bool,
    #[arg(
        long = "position",
        help = "Where a --file query will sit: search (the default; a query file or a hunt) or rule (the query of the --platform's rule block, checked as that block checks it)",
        value_name = "search|rule"
    )]
    pub position: Option<Position>,
    #[command(flatten)]
    pub select: QuerySelect,
    #[command(flatten)]
    pub strictness: QueryStrictness,
    #[arg(
        long = "check-timeout",
        help = "Seconds each query may take on a tenant before its check fails (--live; default: OPENTIDE_QUERY_CHECK_TIMEOUT, else 120)",
        value_name = "SECONDS"
    )]
    pub check_timeout: Option<String>,
}

/// The subcommands of `opentide`.
#[derive(Debug, Subcommand)]
pub enum RootCommand {
    #[command(
        name = "validate",
        about = "Validate objects and queries",
        after_help = "Examples:\n  $ opentide validate\n  $ opentide validate --strict --type rule\n  $ opentide validate --queries warn",
        subcommand_value_name = "COMMAND"
    )]
    Validate(ValidateArgs),
    #[command(
        name = "query",
        about = "Run a read-only query on platform tenants and show rows",
        long_about = "Run a read-only query on platform tenants and show rows\n\nSends the query, or a rule's query, to each selected tenant over the\nwindow and prints at most --limit rows per tenant. No search or rule is\nsaved on the tenant.",
        after_help = "Examples:\n  $ opentide query --platform sentinel 'SecurityEvent | take 10'\n  $ opentide query --platform splunk --rule <rule-uuid> --tenant all --since 7d\n  $ opentide query --platform elastic --language eql --index 'logs-*' --format jsonl 'process where process.name == \"cmd.exe\"'"
    )]
    Query(QueryArgs),
    #[command(
        name = "lint",
        about = "Check file names and recommended metadata",
        long_about = "Check file names and recommended metadata\n\nCatalogue hygiene: filename slugs and recommended metadata, not schema validation.\nA missing optional field is a note: it never fails --strict, and prints with --verbose.",
        after_help = "Examples:\n  $ opentide lint\n  $ opentide lint --fix"
    )]
    Lint(LintArgs),
    #[command(
        name = "info",
        about = "Show repository and platform information",
        after_help = "Examples:\n  $ opentide info\n  $ opentide info --platform sentinel"
    )]
    Info(InfoArgs),
    #[command(
        name = "new",
        about = "Scaffold a threat, objective or rule from its template",
        long_about = "Scaffold a threat, objective or rule from its template\n\nThe new file gets a fresh UUID, today's date, your git author and the organisation `opentide setup --org` configured, and is named the way opentide lint expects. Required values nobody has chosen yet are placeholders, listed in the output: replace them, then run opentide validate --file on the path.",
        after_help = "Examples:\n  $ opentide new threat --name \"Credential Dumping\"",
        subcommand_required = true,
        arg_required_else_help = true,
        subcommand_value_name = "COMMAND"
    )]
    New(NewArgs),
    #[command(
        name = "generate",
        about = "Generate schemas, templates, docs and exports",
        long_about = "Generate schemas, templates, docs and exports\n\nRun with no argument for the full pipeline, or name one or more phases to run only those, in the order given: schemas, templates, vocabs, snippets.\n\nRegenerate editor schemas without paying for documentation: `opentide generate schemas templates vocabs snippets`.",
        after_help = "Examples:\n  $ opentide generate\n  $ opentide generate schemas templates",
        subcommand_value_name = "COMMAND",
        subcommand_precedence_over_arg = true
    )]
    Generate(GenerateArgs),
    #[command(
        name = "rules",
        about = "Detection rule maintenance",
        after_help = "Examples:\n  $ opentide rules unreviewed --older-than 90d",
        subcommand_required = true,
        subcommand_value_name = "COMMAND"
    )]
    Rules(RulesArgs),
    #[command(
        name = "deploy",
        about = "Deploy rules to platform tenants",
        after_help = "Examples:\n  $ opentide deploy --strategy PREVIEW --all --dry-run\n  $ opentide deploy --strategy RELEASE",
        subcommand_value_name = "COMMAND"
    )]
    Deploy(DeployArgs),
    #[command(
        name = "drift",
        about = "Compare each tenant's rules with the repository and report drift",
        subcommand_value_name = "COMMAND",
        long_about = "Compare each tenant's rules with the repository and report drift\n\nEvery rule the repository deploys is compiled for each tenant it reaches,\nas deploy --dry-run compiles it, then read back from the tenant and\ncompared field by field, as a deploy compares it before it writes. A rule\nis in sync when the next deploy would send it nothing. Nothing is written\nto a tenant. Exits 1 when a rule drifted or could not be read, and 2 when\nthe comparison could not run.",
        after_help = "Examples:\n  $ opentide drift\n  $ opentide drift --platform sentinel --tenant prod\n  $ opentide --json drift --format markdown --output drift.md"
    )]
    Drift(DriftArgs),
    #[command(
        name = "exclusions",
        about = "See the rules' exclusions and keep them current on the tenants",
        after_help = "Examples:\n  $ opentide exclusions list\n  $ opentide exclusions explain <rule> --tenant prod\n  $ opentide exclusions hygiene --rearm",
        subcommand_required = true,
        arg_required_else_help = true,
        subcommand_value_name = "COMMAND"
    )]
    Exclusions(ExclusionsArgs),
    #[command(
        name = "backtest",
        about = "Count the alerts a rule would raise over a past window and hold it to its budget",
        long_about = "Count the alerts a rule would raise over a past window and hold it to its budget\n\nReplays each rule on the tenants its release would deploy it to, over whole UTC days, and counts the alerts it would have raised, not the rows its query returns. Nothing is written to a tenant. --plan prints what would be measured with no tenant. Exits 1 when a result is at error level, and 2 on a usage error or a backtest.toml that fails validation.",
        after_help = "Examples:\n  $ opentide backtest --changed --plan\n  $ opentide backtest --uuid 9f3c2a1e-0d4b-4c6e-8a2f-1b7d5e3c9a40 --tenant sentinel-prod"
    )]
    Backtest(BacktestArgs),
    #[command(
        name = "share",
        about = "Publish objects to intelligence platforms",
        after_help = "Examples:\n  $ opentide share --dry-run\n  $ opentide share --target misp-prod",
        subcommand_value_name = "COMMAND"
    )]
    Share(ShareArgs),
    #[command(
        name = "sync",
        about = "Read a tenant's catalogue into the workspace",
        long_about = "Read a tenant's catalogue into the workspace\n\nWrites what a platform's tenant holds (for Sysdig Secure: its runtime\npolicies, macros, lists and rule names; for Splunk: its search macros)\nunder .opentide/catalogs/, for validation and the editor to read.\nRead-only on the tenant.",
        after_help = "Examples:\n  $ opentide sync sysdig\n  $ opentide sync sysdig --tenant prod --check\n  $ opentide sync splunk",
        subcommand_required = true,
        arg_required_else_help = true,
        subcommand_value_name = "COMMAND"
    )]
    Sync(SyncArgs),
    #[command(
        name = "setup",
        about = "Set up a detection repository and its tooling",
        after_help = "Examples:\n  $ opentide setup\n  $ opentide setup --yes --name \"Detections\" --platform sentinel --ci github\n  $ opentide setup --plan --platform sentinel --mcp vscode --hooks --env",
        subcommand_value_name = "COMMAND"
    )]
    Setup(Box<SetupArgs>),
    #[command(
        name = "doctor",
        about = "Check the installation, the workspace and its integrations",
        long_about = "Check the installation, the workspace and its integrations\n\nEach check prints a status, what it found and, when something needs doing,\nthe command that fixes it. Credentials are reported as set or unset, never\nprinted. With --live, each tenant whose credentials are set is also reached:\nthe sign-in a deploy makes, then one read-only request, nothing written.\nExits 1 when any check fails; warnings alone exit 0.",
        after_help = "Examples:\n  $ opentide doctor\n  $ opentide doctor --offline\n  $ opentide doctor --live\n  $ opentide --json doctor"
    )]
    Doctor(DoctorArgs),
    #[command(
        name = "migrate",
        about = "Rewrite objects for a newer opentide model",
        long_about = "Rewrite objects for a newer opentide model\n\nWithout a command, rewrites the Sentinel and Microsoft Defender exclusions\nwritten as query and tenant into name, owner, expires, raw and tenants. It\nasks for --exclusions-owner and --exclusions-expire-in where an entry needs\nthem, and writes nothing until it has them. A dry run unless --apply.",
        after_help = "Examples:\n  $ opentide migrate --exclusions-owner soc --exclusions-expire-in 90d\n  $ opentide migrate --exclusions-owner soc --exclusions-expire-in 90d --apply\n  $ opentide migrate vocab-scope --apply\n  $ opentide migrate carbon-black-report --apply",
        subcommand_value_name = "COMMAND"
    )]
    Migrate(MigrateArgs),
    #[command(
        name = "tui",
        about = "Browse the catalogue and its diagnostics in a terminal UI",
        long_about = "Browse the catalogue and its diagnostics in a terminal UI\n\nA tree of threats, objectives and rules, each object's YAML and the\ndiagnostics from the last validate run, and coverage by ATT&CK technique.\nRun validate, generate and deploy --dry-run from the command palette\n(ctrl+p) or their keys. Needs an interactive terminal: it exits 2 under\n--json, in a pipe, in CI or under a coding agent.",
        after_help = "Examples:\n  $ opentide tui\n  $ opentide --repo path/to/detections tui"
    )]
    Tui(TuiArgs),
    #[command(
        name = "explain",
        about = "Explain a diagnostic code and how to fix it",
        long_about = "Explain a diagnostic code and how to fix it\n\nPrints what the code means, an example, and how to fix it.",
        after_help = "Examples:\n  $ opentide explain vocab_unknown\n  $ opentide explain\n  $ opentide explain query --platform sentinel 'SecurityEvent | take 10'",
        args_conflicts_with_subcommands = true,
        subcommand_value_name = "COMMAND"
    )]
    Explain(ExplainArgs),
    #[command(
        name = "commands",
        about = "List every command and option, for agents",
        long_about = "List every command and option, for agents\n\nEach command comes with its arguments, options (types, choices, defaults,\nenvironment variables) and an example. Add --json for the whole tree in one\ndocument.",
        after_help = "Examples:\n  $ opentide commands\n  $ opentide --json commands"
    )]
    Commands(CommandsArgs),
    #[command(
        name = "mcp",
        about = "Run the opentide MCP server for editors and agents",
        long_about = "Run the opentide MCP server for editors and agents\n\nThe server speaks on stdio. The editor owns the process: stop is the host closing stdin, and reload is the host spawning this command again. There is no reload or stop subcommand.",
        after_help = "Examples:\n  $ opentide mcp start",
        subcommand_required = true,
        arg_required_else_help = true,
        subcommand_value_name = "COMMAND"
    )]
    Mcp(McpArgs),
    #[command(
        name = "lsp",
        about = "Serve the language server for editors",
        long_about = "Serve the language server for editors\n\nThe server is the analysis engine that pip install opentide installs: KQL, SPL, ES|QL, EQL, Kibana KQL, Lucene, Falco, CQL, YARA, Exabeam, YARA-L, Datadog, S1QL, Sigma and Tide YAML. The editor owns the process and speaks the protocol on stdio. On the command line, opentide validate and opentide lint report what it finds.",
        after_help = "Examples:\n  $ opentide lsp start",
        subcommand_required = true,
        arg_required_else_help = true,
        subcommand_value_name = "COMMAND"
    )]
    Lsp(LspArgs),
    #[command(
        name = "serve",
        about = "Run CLI commands in one warm process, for editors",
        long_about = "Run CLI commands in one warm process, for editors\n\nJSON-RPC 2.0 on stdio, one message per line. Each run request executes a\ncommand as opentide --json would and answers with its document and exit\ncode, without starting a new process each time; the read-only commands\nkeep the workspace loaded between runs. The editor owns the process: it\nends on exit or when stdin closes. stdout carries the protocol only; logs\ngo to stderr.",
        after_help = "Examples:\n  $ opentide serve"
    )]
    Serve(ServeArgs),
    #[command(
        name = "document",
        about = "[deprecated] Use opentide generate docs",
        hide = true,
        subcommand_value_name = "COMMAND"
    )]
    Document(DocumentArgs),
    #[command(
        name = "export",
        about = "[deprecated] Use opentide generate exports",
        hide = true,
        subcommand_required = true,
        subcommand_value_name = "COMMAND"
    )]
    Export(ExportArgs),
    #[command(
        name = "extract",
        about = "[deprecated] Use opentide generate extract",
        hide = true,
        subcommand_required = true,
        subcommand_value_name = "COMMAND"
    )]
    Extract(ExtractArgs),
}

/// The subcommands of `opentide extract`.
#[derive(Debug, Subcommand)]
pub enum ExtractCommand {
    #[command(name = "sentinel", about = "")]
    Sentinel(ExtractSentinelArgs),
    #[command(name = "defender", about = "")]
    Defender(ExtractDefenderArgs),
}

/// The subcommands of `opentide export`.
#[derive(Debug, Subcommand)]
pub enum ExportCommand {
    #[command(name = "navigator", about = "")]
    Navigator(ExportNavigatorArgs),
    #[command(name = "objects", about = "")]
    Objects(ExportObjectsArgs),
    #[command(name = "revisions", about = "")]
    Revisions(ExportRevisionsArgs),
}

/// The subcommands of `opentide document`.
#[derive(Debug, Subcommand)]
pub enum DocumentCommand {
    #[command(name = "rules", about = "")]
    Rules(DocumentRulesArgs),
    #[command(name = "objectives", about = "")]
    Objectives(DocumentObjectivesArgs),
    #[command(name = "threats", about = "")]
    Threats(DocumentThreatsArgs),
    #[command(name = "index", about = "")]
    Index(DocumentIndexArgs),
}

/// The subcommands of `opentide lsp`.
#[derive(Debug, Subcommand)]
pub enum LspCommand {
    #[command(
        name = "start",
        about = "Serve LSP on stdio until the editor closes stdin",
        long_about = "Serve the language server protocol on stdio until the editor closes stdin.",
        after_help = "Examples:\n  $ opentide lsp start"
    )]
    Start(LspStartArgs),
}

/// The subcommands of `opentide mcp`.
#[derive(Debug, Subcommand)]
pub enum McpCommand {
    #[command(
        name = "start",
        about = "Serve MCP on stdio until the host closes stdin",
        long_about = "Block on stdio until the host closes stdin. stdout is JSON-RPC only.",
        after_help = "Examples:\n  $ opentide mcp start"
    )]
    Start(McpStartArgs),
}

/// The subcommands of `opentide migrate`.
#[derive(Debug, Subcommand)]
pub enum MigrateCommand {
    #[command(
        name = "vocab-scope",
        about = "Re-prefix stage-scoped vocabulary values",
        long_about = "Re-prefix stage-scoped vocabulary values (`Process` -> `Host::Process`).\n\nApplies only mechanical outcomes: a key defined under exactly one stage,\nand a stage whose casing drifted. A key defined under several stages is\nreported, never guessed. Exits 2 when anything is left for a human.",
        after_help = "Examples:\n  $ opentide migrate vocab-scope\n  $ opentide migrate vocab-scope --apply"
    )]
    VocabScope(MigrateVocabScopeArgs),
    #[command(
        name = "carbon-black-report",
        about = "Remove the Carbon Black Cloud block's report key",
        long_about = "Remove the Carbon Black Cloud block's report key.\n\nEach rule deploys as its own report, titled with its name, so a block that\nstill sets report no longer validates (carbon_black_report_removed). The\nkey's lines are deleted and nothing else; a file that cannot be edited so\nis left as it is, reported, and exits 1.",
        after_help = "Examples:\n  $ opentide migrate carbon-black-report\n  $ opentide migrate carbon-black-report --apply"
    )]
    CarbonBlackReport(MigrateCarbonBlackReportArgs),
}

/// The subcommands of `opentide setup`.
#[derive(Debug, Subcommand)]
pub enum SetupCommand {
    #[command(
        name = "repo",
        about = "Scaffold a detection repository",
        long_about = "Scaffold a detection repository.",
        after_help = "Examples:\n  $ opentide setup repo --yes --name \"Detections\" --platform sentinel"
    )]
    Repo(SetupRepoArgs),
    #[command(
        name = "platforms",
        about = "Enable platform configuration files",
        long_about = "Create and enable platform configuration files in `.opentide/configurations/platforms/`.",
        after_help = "Examples:\n  $ opentide setup platforms --sentinel --splunk --yes"
    )]
    Platforms(SetupPlatformsArgs),
    #[command(
        name = "ci",
        about = "Write CI/CD pipeline files",
        long_about = "Generate CI/CD pipeline files (platforms discovered from repo config).",
        after_help = "Examples:\n  $ opentide setup ci github --yes"
    )]
    Ci(SetupCiArgs),
    #[command(
        name = "env",
        about = "Write .env.example and ignore .env",
        long_about = "Write `.env.example` with `OPENTIDE_REPO_ROOT` and ignore `.env`.",
        after_help = "Examples:\n  $ opentide setup env --yes"
    )]
    Env(SetupEnvArgs),
    #[command(
        name = "hooks",
        about = "Validate objects on every commit",
        long_about = "Configure validate-on-commit hooks (pre-commit config + Git hook).",
        after_help = "Examples:\n  $ opentide setup hooks --yes"
    )]
    Hooks(SetupHooksArgs),
    #[command(
        name = "mcp",
        about = "Write MCP configuration for editors and agents",
        long_about = "Write opentide MCP configuration for editors and agents.",
        after_help = "Examples:\n  $ opentide setup mcp --vscode --yes"
    )]
    Mcp(SetupMcpArgs),
    #[command(
        name = "vscode",
        about = "Write VS Code snippets and recommend the opentide extension",
        long_about = "Recommend the opentide extension and write snippets. Default: both.\n\nThe recommended way to use opentide in VS Code is the opentide extension (opentide.opentide-vscode on the VS Code Marketplace, opentidehq.opentide on Open VSX). It bundles opentide, so nothing else is installed. This command is an alternative for setups without it.",
        after_help = "Install the extension (recommended):\n  $ code --install-extension opentide.opentide-vscode\n\nExamples:\n  $ opentide setup vscode --settings"
    )]
    Vscode(SetupVscodeArgs),
    #[command(
        name = "skills",
        about = "Discover and install agent skills",
        long_about = "Agent skills discovery and installation",
        after_help = "Examples:\n  $ opentide setup skills --claude-code --yes",
        subcommand_value_name = "COMMAND"
    )]
    Skills(SetupSkillsArgs),
}

/// The subcommands of `opentide setup skills`.
#[derive(Debug, Subcommand)]
pub enum SetupSkillsCommand {
    #[command(
        name = "discover",
        about = "List the skills in the opentidehq/skills catalogue",
        long_about = "List skills from the opentidehq/skills catalogue.",
        after_help = "Examples:\n  $ opentide setup skills discover --query sigma"
    )]
    Discover(SetupSkillsDiscoverArgs),
    #[command(
        name = "show",
        about = "Show one skill from the catalogue",
        long_about = "Show details for one skill from the catalogue.",
        after_help = "Examples:\n  $ opentide setup skills show <slug>"
    )]
    Show(SetupSkillsShowArgs),
}

/// The subcommands of `opentide share`.
#[derive(Debug, Subcommand)]
pub enum ShareCommand {
    #[command(
        name = "push",
        about = "Create or update one MISP event per selected object",
        long_about = "Create or update one MISP Event per selected Tide object.",
        after_help = "Examples:\n  $ opentide share push --target misp-prod"
    )]
    Push(SharePushArgs),
    #[command(
        name = "preview",
        about = "Show what push would do, without a request",
        long_about = "Show what push would do. Makes no request and writes nothing.",
        after_help = "Examples:\n  $ opentide share preview"
    )]
    Preview(SharePreviewArgs),
    #[command(
        name = "status",
        about = "Compare the local ledger with object versions",
        long_about = "Compare the local ledger with object versions. Does not contact the destination.",
        after_help = "Examples:\n  $ opentide share status"
    )]
    Status(ShareStatusArgs),
    #[command(
        name = "retract",
        about = "Unpublish or delete a shared event",
        long_about = "Unpublish a shared event, or delete it when `--delete --yes` is set.",
        after_help = "Examples:\n  $ opentide share retract --uuid <uuid>"
    )]
    Retract(ShareRetractArgs),
    #[command(
        name = "targets",
        about = "List sharing destinations, never their API keys",
        long_about = "List sharing destinations. The API key is never printed.",
        after_help = "Examples:\n  $ opentide share targets"
    )]
    Targets(ShareTargetsArgs),
}

/// The subcommands of `opentide deploy`.
#[derive(Debug, Subcommand)]
pub enum DeployCommand {
    #[command(
        name = "migrate-state",
        about = "Move vendor ids from rules into deployment state",
        long_about = "Move vendor rule ids off rules into .opentide/states/deployment/ (no vendor calls).\n\nRefuses with deployment_state_ignored, and edits nothing, while .gitignore\nhides .opentide/states/deployment/. Exits 1 when any rule cannot be migrated;\nids dropped from other platforms (external_id_unused) are warnings only.",
        after_help = "Examples:\n  $ opentide deploy migrate-state"
    )]
    MigrateState(DeployMigrateStateArgs),
    #[command(
        name = "replay-state",
        about = "Replay one commit's deployment-state changes onto the checkout (CI write-back)",
        long_about = "Replay one commit's deployment-state changes onto the checkout (CI write-back).\n\nThe generated production write-back runs it when its rule files conflict\nwith a concurrent merge: only the bindings <state_commit> changed against\nits parent are applied to the checkout's shards, so ids other runs recorded\nare kept. A binding both runs changed keeps this commit's id and prints\ndeployment_state_conflict with both ids. No vendor calls.",
        after_help = "Examples:\n  $ opentide deploy replay-state HEAD"
    )]
    ReplayState(DeployReplayStateArgs),
    #[command(
        name = "retire-staging",
        about = "Delete closed pull requests' staging copies (CI staging cleanup)",
        long_about = "Delete closed pull requests' staging copies (CI staging cleanup).\n\nReads every inflight id record under .opentide/inflight/deployment/: the\nchanges --closed-unmerged and --change-states name closed without merging\nleave every list, and a binding no open or merged change holds is deleted\non its staging tenant, as is every displaced and duplicates id, after the ownership check and, on a\ntenant that accepts RELEASE, the default-branch guard. Each record is\nwritten as the deletes leave it; a delete that fails keeps its entry for\nthe next run (staging_retire_failed, exit 1). Run it on a checkout of the\nfetched default-branch tip (staging_tip_unread otherwise). Writes no shard.",
        after_help = "Examples:\n  $ opentide deploy retire-staging --closed-unmerged 41\n  $ opentide deploy retire-staging --change-states states.json\n  $ opentide --json deploy retire-staging --forge gitlab --closed-unmerged 7"
    )]
    RetireStaging(DeployRetireStagingArgs),
    #[command(
        name = "change-states",
        about = "Ask the forge which recorded changes merged, are open or closed (CI cleanup and production)",
        long_about = "Ask the forge which recorded changes merged, are open or closed (CI cleanup and production).\n\nReads the change numbers the inflight id records under .opentide/inflight/\nname for the forge, asks the forge for each one with the job's read token\n(GITHUB_TOKEN; CI_JOB_TOKEN, or OPENTIDE_FORGE_TOKEN when set; SYSTEM_ACCESSTOKEN;\nOPENTIDE_FORGE_TOKEN on an Azure pipeline that builds a GitHub repository),\nand writes the answers to --output as a --change-states file for\nretire-staging and for the RELEASE deploy's fold. A change merged into a\nbranch other than the default branch is written closed. With no recorded\nchange it writes the empty answer and needs no token. Any fault writes no\nfile and removes --output (change_states_unanswered, exit 1): retire-staging\nthen runs without it and the age rule decides, and the RELEASE deploy folds\nfrom the rule versions.",
        after_help = "Examples:\n  $ opentide deploy change-states --output change-states.json\n  $ opentide --json deploy change-states --forge gitlab --output change-states.json"
    )]
    ChangeStates(DeployChangeStatesArgs),
    #[command(
        name = "metadata",
        about = "Reserved for a future metadata deployment implementation.",
        hide = true
    )]
    Metadata(DeployMetadataArgs),
}

/// The subcommands of `opentide rules`.
#[derive(Debug, Subcommand)]
pub enum RulesCommand {
    #[command(
        name = "unreviewed",
        about = "List rules not reviewed within a window",
        long_about = "List rules with no review date, or a review older than the window.\n\n`rule::1.0` is always listed. `rule::1.1` is listed when `metadata.reviewed`\nis absent or strictly earlier than now minus the window. This command does not\nmodify rules.",
        after_help = "Examples:\n  $ opentide rules unreviewed --older-than 90d"
    )]
    Unreviewed(RulesUnreviewedArgs),
}

/// The subcommands of `opentide generate`.
#[derive(Debug, Subcommand)]
pub enum GenerateCommand {
    #[command(
        name = "explorer",
        about = "Write the explorer bundle and search index",
        long_about = "Write explorer.bundle.json and explorer.search.json under .opentide/exports/.",
        after_help = "Examples:\n  $ opentide generate explorer"
    )]
    Explorer(GenerateExplorerArgs),
    #[command(
        name = "docs",
        about = "Generate markdown documentation for detection objects",
        after_help = "Examples:\n  $ opentide generate docs\n  $ opentide generate docs --changed",
        subcommand_value_name = "COMMAND"
    )]
    Docs(GenerateDocsArgs),
    #[command(
        name = "exports",
        about = "Export catalogue artefacts",
        after_help = "Examples:\n  $ opentide generate exports",
        subcommand_value_name = "COMMAND"
    )]
    Exports(GenerateExportsArgs),
    #[command(
        name = "extract",
        about = "Import rules from external platforms",
        after_help = "Examples:\n  $ opentide generate extract sentinel",
        subcommand_required = true,
        subcommand_value_name = "COMMAND"
    )]
    Extract(GenerateExtractArgs),
    #[command(
        name = "inflight",
        about = "Inflight preview shard generation and prune",
        after_help = "Examples:\n  $ opentide generate inflight",
        subcommand_value_name = "COMMAND"
    )]
    Inflight(GenerateInflightArgs),
}

/// The subcommands of `opentide generate inflight`.
#[derive(Debug, Subcommand)]
pub enum GenerateInflightCommand {
    #[command(
        name = "prune",
        about = "Remove inflight shards already on the default branch",
        long_about = "Remove inflight shards superseded by committed objects on the default branch.",
        after_help = "Examples:\n  $ opentide generate inflight prune"
    )]
    Prune(GenerateInflightPruneArgs),
}

/// The subcommands of `opentide generate extract`.
#[derive(Debug, Subcommand)]
pub enum GenerateExtractCommand {
    #[command(
        name = "sentinel",
        about = "Import Sentinel analytics rules",
        long_about = "Import Sentinel analytics rules (needs Sentinel tenant credentials).",
        after_help = "Examples:\n  $ opentide generate extract sentinel"
    )]
    Sentinel(GenerateExtractSentinelArgs),
    #[command(
        name = "defender",
        about = "Import Defender custom detections",
        long_about = "Import Defender custom detections (needs tenant credentials).",
        after_help = "Examples:\n  $ opentide generate extract defender"
    )]
    Defender(GenerateExtractDefenderArgs),
    #[command(
        name = "elastic",
        about = "Import Elastic Security detection rules",
        long_about = "Import Elastic Security detection rules (needs tenant credentials).",
        after_help = "Examples:\n  $ opentide generate extract elastic --space default"
    )]
    Elastic(GenerateExtractElasticArgs),
}

/// The subcommands of `opentide generate exports`.
#[derive(Debug, Subcommand)]
pub enum GenerateExportsCommand {
    #[command(
        name = "navigator",
        about = "Export the ATT&CK Navigator layer",
        long_about = "",
        after_help = "Examples:\n  $ opentide generate exports navigator"
    )]
    Navigator(GenerateExportsNavigatorArgs),
    #[command(
        name = "objects",
        about = "Export every object as one JSON file",
        long_about = "",
        after_help = "Examples:\n  $ opentide generate exports objects"
    )]
    Objects(GenerateExportsObjectsArgs),
    #[command(
        name = "revisions",
        about = "Export the revisions snapshot",
        long_about = "",
        after_help = "Examples:\n  $ opentide generate exports revisions"
    )]
    Revisions(GenerateExportsRevisionsArgs),
}

/// The subcommands of `opentide generate docs`.
#[derive(Debug, Subcommand)]
pub enum GenerateDocsCommand {
    #[command(
        name = "rules",
        about = "Generate rule documentation",
        long_about = "",
        after_help = "Examples:\n  $ opentide generate docs rules"
    )]
    Rules(GenerateDocsRulesArgs),
    #[command(
        name = "objectives",
        about = "Generate objective documentation",
        long_about = "",
        after_help = "Examples:\n  $ opentide generate docs objectives"
    )]
    Objectives(GenerateDocsObjectivesArgs),
    #[command(
        name = "threats",
        about = "Generate threat documentation",
        long_about = "",
        after_help = "Examples:\n  $ opentide generate docs threats"
    )]
    Threats(GenerateDocsThreatsArgs),
    #[command(
        name = "index",
        about = "Generate the documentation index pages",
        long_about = "",
        after_help = "Examples:\n  $ opentide generate docs index"
    )]
    Index(GenerateDocsIndexArgs),
}

/// The subcommands of `opentide new`.
#[derive(Debug, Subcommand)]
pub enum NewCommand {
    #[command(
        name = "threat",
        about = "Scaffold a threat",
        long_about = "Scaffold a threat.",
        after_help = "Examples:\n  $ opentide new threat --name \"Credential Dumping\""
    )]
    Threat(NewThreatArgs),
    #[command(
        name = "objective",
        about = "Scaffold a detection objective",
        long_about = "Scaffold a detection objective.",
        after_help = "Examples:\n  $ opentide new objective --name \"Detect Credential Dumping\" --threat <threat-uuid>"
    )]
    Objective(NewObjectiveArgs),
    #[command(
        name = "rule",
        about = "Scaffold a detection rule",
        long_about = "Scaffold a detection rule.",
        after_help = "Examples:\n  $ opentide new rule --name \"Suspicious LSASS Access\" --platform sentinel --objective <objective-uuid>"
    )]
    Rule(NewRuleArgs),
}

/// The subcommands of `opentide validate`.
#[derive(Debug, Subcommand)]
pub enum ValidateCommand {
    #[command(
        name = "query",
        about = "Check rule queries offline, or on the tenants (--live)",
        long_about = "Check rule queries offline with the analysis engine, or on the tenants (--live).\n\nOffline, the engine reports the queries the platform would reject, as\n`opentide validate` does; `opentide lint` reports their style.",
        after_help = "Examples:\n  $ opentide validate query\n  $ opentide validate query --platform splunk --changed\n  $ opentide validate query --file hunting/lsass.kql\n  $ opentide validate query --platform sentinel --live",
        // `mut_arg` moves the argument it changes to the end, so every one
        // from `--file` on is named, in order: the catalogue lists them as
        // they were declared.
        mut_arg("file", |arg| arg.help(validate_query_file_help())),
        mut_arg("uuid", |arg| arg.help("Check only the rule with this UUID (repeatable)")),
        mut_arg("strict", |arg| arg),
        mut_arg("queries", |arg| arg
            .help("How a rejected query is reported offline: error (the default) or warn")
            .value_name("error|warn")),
        mut_arg("check_timeout", |arg| arg)
    )]
    Query(ValidateQueryArgs),
}

#[cfg(test)]
mod tests {
    use clap::{Args, ValueEnum};

    use super::{Platform, SetupPlatformsArgs};
    use opentide_schema::platforms::{IDS, select};

    #[test]
    fn platform_choices_are_the_platform_tables_in_its_order() {
        let names: Vec<String> = Platform::value_variants()
            .iter()
            .filter_map(|platform| platform.to_possible_value())
            .map(|value| value.get_name().to_owned())
            .collect();
        assert_eq!(names, IDS);
    }

    #[test]
    fn setup_platforms_has_one_flag_per_platform_in_the_tables_order() {
        let command = SetupPlatformsArgs::augment_args(clap::Command::new("platforms"));
        let flags: Vec<(String, String)> = command
            .get_arguments()
            .filter(|arg| opentide_schema::platforms::is_builtin(arg.get_id().as_str()))
            .map(|arg| {
                (
                    arg.get_id().to_string(),
                    arg.get_help().map(ToString::to_string).unwrap_or_default(),
                )
            })
            .collect();
        let expected: Vec<String> = IDS.iter().map(|id| (*id).to_owned()).collect();
        let ids: Vec<String> = flags.iter().map(|(id, _)| id.clone()).collect();
        assert_eq!(ids, expected);
        for (platform, (id, help)) in select(|_| true).into_iter().zip(&flags) {
            assert_eq!(platform.id, id);
            assert!(
                help.starts_with(&format!("Enable {}", platform.label)),
                "{id}: {help}"
            );
            let long = arg_long(&command, id);
            assert_eq!(long, id.replace('_', "-"), "{id}");
        }
    }

    fn arg_long(command: &clap::Command, id: &str) -> String {
        command
            .get_arguments()
            .find(|arg| arg.get_id() == id)
            .and_then(clap::Arg::get_long)
            .unwrap_or_default()
            .to_owned()
    }

    #[test]
    fn each_check_name_on_the_command_line_is_that_check_in_the_workspace() {
        use super::{Check, Check2};
        use opentide_workspace::lint::LintCheck;
        use opentide_workspace::validate::Check as Validation;

        for (flag, check) in [
            (Check::IdUniqueness, Validation::IdUniqueness),
            (Check::UuidFormat, Validation::UuidFormat),
        ] {
            assert_eq!(Validation::from(flag), check);
            assert_eq!(flag.to_possible_value().unwrap().get_name(), check.name());
        }
        assert_eq!(
            LintCheck::from(Check2::Placeholders),
            LintCheck::Placeholders
        );
    }
}
