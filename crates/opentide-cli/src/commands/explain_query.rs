//! `opentide explain query`: what the engine does with a query or a rule, as its
//! module of the detection MIR (`specs/mir.md`, `mir::1.0`; #4524).
//!
//! It reads the workspace and no tenant. What an author cannot see in the query
//! comes first: what the vendor does not document, what cannot be computed from
//! the query, and each limit that the engine adds. Then comes the module, as text,
//! or with `--json` as the specification writes it.
//!
//! Verus: out of scope (rule 4): a command's I/O, over the workspace's files; that a module
//! keeps its query is `opentide-lower`'s `seal`, proved

use std::fmt::Write as _;
use std::path::Path;
use std::sync::Arc;

use opentide_compile::Rule;
use opentide_compile::backtest::extract;
use opentide_compile::exclusions::{self, Target, Written};
use opentide_compile::{harfanglab, modifiers};
use opentide_core::splunk_macros::{MacroWorkspace, Tenant, calls};
use opentide_core::sysdig::{DefinitionKind, FalcoWorkspace};
use opentide_lower::explain::{self, Notes};
use opentide_lower::falco::Definitions;
use opentide_lower::language::{self, Elastic, Given, Runs};
use opentide_lower::session::Lowered;
use opentide_lower::spl;
use opentide_schema::objects::platform::harfanglab::document::sigma;
use opentide_schema::platforms::{self, PlatformId, PlatformKey};
use opentide_schema::vocab::Vocabularies;
use opentide_workspace::Workspace;

use super::result::{ExitCode, Status};
use super::{Block, Report, Terminal, placement};
use crate::env::Env;
use crate::envelope::{Failure, code};
use crate::json::{Json, Object};

/// Why a YARA rule is not explained.
const YARA: &str = "a YARA rule reads a file and not events, so it has no module";

/// The command's name in the envelope.
pub const COMMAND: &str = "explain query";

/// `explain query`'s options.
#[derive(Clone, Debug, Default)]
pub struct Args {
    /// The query (`-` reads stdin).
    pub query: Option<String>,
    /// `--platform`.
    pub platform: Option<String>,
    /// `--language`.
    pub language: Option<String>,
    /// `--rule`.
    pub rule: Option<String>,
    /// `--file`.
    pub file: Option<String>,
    /// `--query-file`.
    pub query_file: Option<String>,
    /// `--tenant`.
    pub tenant: Option<String>,
}

impl From<&crate::tree::ExplainQueryArgs> for Args {
    fn from(args: &crate::tree::ExplainQueryArgs) -> Self {
        Self {
            query: args.query.clone(),
            platform: args.platform.as_ref().map(|platform| platform.0.clone()),
            language: args.language.clone(),
            rule: args.rule.clone(),
            file: args.file.clone(),
            query_file: args.query_file.clone(),
            tenant: args.tenant.clone(),
        }
    }
}

/// What a run reads besides its options.
#[derive(Clone, Copy)]
pub struct Context<'a> {
    /// `--repo`.
    pub repo: Option<&'a str>,
    /// The environment.
    pub env: &'a Env,
    /// The working directory.
    pub cwd: &'a Path,
    /// The streams.
    pub terminal: &'a Terminal,
    /// stdin, read whole (`QUERY` of `-`), or why it could not be read.
    pub stdin: &'a dyn Fn() -> std::io::Result<String>,
}

impl std::fmt::Debug for Context<'_> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Context")
            .field("repo", &self.repo)
            .field("cwd", &self.cwd)
            .finish_non_exhaustive()
    }
}

/// A query to explain, with what is known of it.
#[derive(Default)]
struct Asked {
    platform: Option<PlatformId>,
    language: String,
    label: Option<String>,
    /// The query as its author wrote it: every place is in it.
    text: String,
    /// The text that deploy sends, when exclusions were compiled into the query.
    sent: Option<Written>,
    /// The exclusions that deploy sends beside the query: a Sysdig rule's exceptions,
    /// or one of an Elastic rule's `filters`.
    beside: Option<Written>,
    falco: Definitions,
    /// The macros of the Splunk tenant it runs on.
    macros: Option<(Arc<MacroWorkspace>, Tenant)>,
    /// What an Elastic rule says of its query.
    elastic: Elastic,
    /// The rule around it, where the module can say it.
    level: Option<extract::Level>,
    /// What of the rule its module does not say.
    missing: Vec<String>,
    /// Why there is no query to lower.
    without: Option<String>,
}

impl Asked {
    /// The query as deploy sends it.
    fn deployed(&self) -> &str {
        self.sent
            .as_ref()
            .map_or(self.text.as_str(), |sent| &sent.query)
    }
}

/// A query, explained.
struct Explained {
    asked: Asked,
    /// The module as the specification writes it, with its text and its notes.
    module: Option<(String, String, Notes)>,
    left_out: Vec<(usize, usize, String)>,
    /// What of an exclusion the module leaves out: its name, and why.
    left_out_of_exclusions: Vec<(String, &'static str)>,
    /// Why there is no module.
    reason: Option<String>,
}

fn usage(message: impl Into<String>, argument: &str, failure_code: &str) -> Box<Report> {
    let mut failure = Failure::new(failure_code, message);
    failure.argument = Some(argument.to_owned());
    Box::new(Report::failed(COMMAND, ExitCode::Usage, failure))
}

/// Runs `explain query`.
pub fn run(args: &Args, cx: &Context<'_>) -> Report {
    let asked = match asked(args, cx) {
        Ok(asked) => asked,
        Err(refused) => return *refused,
    };
    let (rule, queries) = asked;
    let explained: Vec<Explained> = queries.into_iter().map(explain).collect();
    report(rule.as_ref(), &explained, cx.terminal)
}

/// The queries the options name, and the rule they are of.
fn asked(args: &Args, cx: &Context<'_>) -> Result<(Option<Rule>, Vec<Asked>), Box<Report>> {
    let sources: Vec<&str> = [
        ("QUERY", args.query.is_some()),
        ("--query-file", args.query_file.is_some()),
        ("--rule", args.rule.is_some()),
        ("--file", args.file.is_some()),
    ]
    .into_iter()
    .filter_map(|(name, given)| given.then_some(name))
    .collect();
    match sources.as_slice() {
        [] => Err(usage(
            "nothing to explain: give a QUERY, --query-file, --rule or --file",
            "QUERY",
            code::USAGE_MISSING_OPTION,
        )),
        ["--rule" | "--file"] => {
            if args.language.is_some() {
                return Err(usage(
                    "--language is for a QUERY or a --query-file: a rule's block says its own",
                    "--language",
                    code::USAGE_ERROR,
                ));
            }
            of_rule(args, cx)
        }
        [one] => {
            if args.tenant.is_some() {
                return Err(usage(
                    "--tenant is for --rule and --file: it chooses the tenant whose modifiers and \
                     exclusions the rule gets",
                    "--tenant",
                    code::USAGE_ERROR,
                ));
            }
            of_text(args, cx, one).map(|asked| (None, vec![asked]))
        }
        [_, second, ..] => Err(usage(
            format!("{} cannot be combined: give one", sources.join(" and ")),
            second,
            code::USAGE_ERROR,
        )),
    }
}

/// A query given as text.
fn of_text(args: &Args, cx: &Context<'_>, source: &str) -> Result<Asked, Box<Report>> {
    let unreadable = |message| usage(message, source, code::USAGE_INVALID_VALUE);
    let text = if let Some(file) = &args.query_file {
        let bytes = opentide_workspace::read_bounded(cx.cwd.join(file))
            .map_err(|error| unreadable(format!("cannot read --query-file {file}: {error}")))?;
        crate::queries::decode(&bytes)
            .map_err(|error| unreadable(format!("cannot read --query-file {file}: {error}")))?
    } else if args.query.as_deref() == Some("-") {
        (cx.stdin)()
            .map_err(|error| unreadable(format!("cannot read the query from stdin: {error}")))?
    } else {
        args.query.clone().unwrap_or_default()
    };
    let text = opentide_core::strip_bom(&text).trim_end().to_owned();
    if text.trim().is_empty() {
        return Err(unreadable("the query is empty".to_owned()));
    }
    let platform = args.platform.as_deref().and_then(PlatformId::parse);
    if let (Some(name), None) = (&args.platform, platform) {
        return Err(usage(
            format!("{name} is a plugin's platform: opentide has no module for its queries"),
            "--platform",
            code::USAGE_INVALID_VALUE,
        ));
    }
    let takes = platform.map_or_else(|| language::LANGUAGES.to_vec(), languages_of);
    let by_name = args.query_file.as_deref().and_then(|file| {
        super::validate_query::query_file_language_on(file, args.platform.as_deref())
    });
    let language = match (&args.language, by_name) {
        (Some(language), _) => language.clone(),
        (None, Some(language)) => language.as_str().to_owned(),
        // The first that has a module: HarfangLab's Sigma, and not its YARA.
        (None, None) if platform.is_some() => takes
            .iter()
            .find(|language| language::LANGUAGES.contains(language))
            .or(takes.first())
            .copied()
            .unwrap_or_default()
            .to_owned(),
        (None, None) => {
            return Err(usage(
                "which language is the query in? pass --platform or --language",
                "--platform",
                code::USAGE_MISSING_OPTION,
            ));
        }
    };
    if !takes.contains(&language.as_str()) {
        let of = platform.map_or("opentide explains", PlatformId::as_str);
        return Err(usage(
            format!("{of}: {}; not {language}", takes.join(", ")),
            if args.language.is_some() {
                "--language"
            } else {
                source
            },
            code::USAGE_INVALID_VALUE,
        ));
    }
    Ok(Asked {
        platform,
        language,
        text,
        ..Asked::default()
    })
}

/// The languages of a platform's queries: its rules' first, then its searches'.
fn languages_of(platform: PlatformId) -> Vec<&'static str> {
    let mut all: Vec<&str> = Vec::new();
    if let Some(row) = platforms::get(platform.as_str()) {
        for language in row.offline_languages.iter().chain(row.runner_languages) {
            if !all.contains(language) {
                all.push(language);
            }
        }
    }
    all
}

/// The queries of a rule, one block after another.
fn of_rule(args: &Args, cx: &Context<'_>) -> Result<(Option<Rule>, Vec<Asked>), Box<Report>> {
    let rule = super::query_rule::load(
        args.rule.as_deref(),
        args.file.as_deref(),
        cx.repo,
        cx.env,
        cx.cwd,
    )
    .map_err(|refusal| {
        let mut report = usage(refusal.message, refusal.argument, code::USAGE_INVALID_VALUE);
        if let Some(failure) = &mut report.outcome.failure {
            failure.suggestion = refusal.suggestion;
        }
        report
    })?;
    let failed = |message: String| {
        let failure = Failure::new(super::COMMAND_FAILED, message);
        Box::new(Report::failed(COMMAND, ExitCode::Failure, failure))
    };
    let blocks: Vec<PlatformId> = PlatformId::ALL
        .into_iter()
        .filter(|id| rule.block(id.as_str()).is_some())
        .filter(|id| {
            args.platform
                .as_deref()
                .is_none_or(|name| name == id.as_str())
        })
        .collect();
    if blocks.is_empty() {
        let what = args.platform.as_deref().unwrap_or("platform");
        return Err(usage(
            format!("rule {:?} has no {what} configuration", rule.name),
            "--platform",
            code::USAGE_INVALID_VALUE,
        ));
    }
    let (_, options) = placement(cx.repo, cx.env, cx.cwd);
    let workspace = super::open(options).map_err(failed)?;
    let owned = opentide_compile::Owned::new(
        &Vocabularies::bundled(),
        &workspace.configuration().resolved,
    )
    .map_err(|error| {
        let failure = Failure::new(error.code(), error.to_string());
        Box::new(Report::failed(COMMAND, ExitCode::Failure, failure))
    })?;
    if let Some(tenant) = &args.tenant {
        let known: Vec<&str> = blocks
            .iter()
            .flat_map(|id| owned.config.tenants(id.as_str()))
            .map(|tenant| tenant.name.as_str())
            .collect();
        if !known.contains(&tenant.as_str()) {
            let mut report = usage(
                format!(
                    "no tenant named {tenant:?} on the rule's platforms; configured: {}",
                    if known.is_empty() {
                        "none".to_owned()
                    } else {
                        known.join(", ")
                    }
                ),
                "--tenant",
                code::USAGE_INVALID_VALUE,
            );
            if let Some(failure) = &mut report.outcome.failure {
                failure.suggestion = crate::suggest::did_you_mean(tenant, known);
            }
            return Err(report);
        }
    }
    let mut all = Vec::new();
    for platform in blocks {
        let one = Of {
            rule: &rule,
            platform,
            tenant: args.tenant.as_deref(),
            owned: &owned,
            workspace: &workspace,
        };
        all.extend(one.queries().unwrap_or_else(|why| {
            vec![Asked {
                platform: Some(platform),
                language: languages_of(platform)
                    .first()
                    .copied()
                    .unwrap_or("")
                    .to_owned(),
                without: Some(why),
                ..Asked::default()
            }]
        }));
    }
    crate::app::release(workspace);
    Ok((Some(rule), all))
}

/// One block of a rule.
struct Of<'a> {
    rule: &'a Rule,
    platform: PlatformId,
    tenant: Option<&'a str>,
    owned: &'a opentide_compile::Owned,
    workspace: &'a Workspace,
}

impl Of<'_> {
    /// Its queries, or why it has none that a module can say.
    fn queries(&self) -> Result<Vec<Asked>, String> {
        let name = self.platform.as_str();
        let edits = self.owned.config.modifiers(name);
        let mut missing = Vec::new();
        let sent = if let Some(tenant) = self.tenant {
            let key = PlatformKey::from(self.platform);
            modifiers::rule_for_tenant(edits, &key, self.rule, tenant)
                .map_err(|error| error.reason)?
        } else {
            if !edits.is_empty() {
                missing.push(format!(
                    "the [[modifiers]] of {name}, which depend on the tenant: pass --tenant"
                ));
            }
            std::borrow::Cow::Borrowed(self.rule)
        };
        self.exclusions(&sent, &mut missing)?;
        let mut all = self.texts(&sent, &mut missing)?;
        let setup = self.setup();
        let block = sent.block(name).cloned().unwrap_or(Json::Null);
        let level = extract::level(self.platform, &sent.uuid, &block, &setup);
        match (level, all.as_mut_slice()) {
            (Ok(level), [one]) => {
                missing.extend(level.missing.iter().cloned());
                one.level = Some(level);
            }
            (Ok(_), several) => missing.push(format!(
                "when it runs and what it raises, which joins its {} queries",
                several.len()
            )),
            (Err(why), _) => missing.push(format!("when it runs and what it raises: {why}")),
        }
        for one in &mut all {
            one.missing.splice(0..0, missing.iter().cloned());
        }
        Ok(all)
    }

    /// The tenant asked for. An exclusion that names tenants reaches none of `""`.
    fn tenant(&self) -> &str {
        self.tenant.unwrap_or_default()
    }

    /// Refuses the block where deploy does, for an exclusion that its platform
    /// can't write, and notes those that need a tenant to be said.
    fn exclusions(&self, sent: &Rule, missing: &mut Vec<String>) -> Result<(), String> {
        let name = self.platform.as_str();
        let cx = self.owned.context(self.workspace.index());
        if let Some(finding) = exclusions::unsupported(&cx, sent, name, self.tenant()) {
            return Err(finding.message.trim_end_matches(" on tenant ").to_owned());
        }
        if self.tenant.is_some() {
            return Ok(());
        }
        let shared = exclusions::shared(&cx, sent, name)
            .map_err(|findings| exclusions::described(&findings))?;
        let written = sent
            .block(name)
            .and_then(|block| block.get("exclusions"))
            .and_then(Json::as_array);
        let own = written
            .into_iter()
            .flatten()
            .any(|entry| entry.get("tenants").is_some_and(|all| !all.is_null()));
        if own || shared.iter().any(|entry| entry.exclusion.tenants.is_some()) {
            missing.push("the exclusions of some tenants: pass --tenant".to_owned());
        }
        Ok(())
    }

    /// The texts a deploy sends for it.
    fn texts(&self, sent: &Rule, missing: &mut Vec<String>) -> Result<Vec<Asked>, String> {
        let one = |language: &str, text: String| Asked {
            platform: Some(self.platform),
            language: language.to_owned(),
            text,
            ..Asked::default()
        };
        match self.platform {
            PlatformId::GoogleSecops => {
                let cx = self.owned.context(self.workspace.index());
                let written =
                    opentide_compile::google_secops::assemble_written(&cx, sent, self.tenant())
                        .map_err(|error| error.reason)?;
                let own = if written.entries.is_empty() {
                    written.query.clone()
                } else {
                    // The rule of a tenant that no exclusion is for.
                    opentide_compile::google_secops::own_text(&cx, sent)
                        .map_err(|error| error.reason)?
                };
                Ok(vec![excluded(one("yaral", own), written)])
            }
            PlatformId::Sysdig => self.falco(sent, missing).map(|of| vec![of]),
            PlatformId::Bitdefender => Err(YARA.to_owned()),
            PlatformId::Harfanglab => {
                if harfanglab::Kind::of(sent) == Some(harfanglab::Kind::Yara) {
                    return Err(YARA.to_owned());
                }
                let mut document = String::new();
                sigma::write(sent.node.node(), None, &mut document)
                    .ok_or("the block has no Sigma rule that a deploy can write")?;
                let cx = self.owned.context(self.workspace.index());
                let written = harfanglab::written_exclusions(&cx, sent, &document, self.tenant())
                    .map_err(|error| error.reason)?;
                Ok(vec![excluded(one("sigma", document), written)])
            }
            _ => {
                let name = self.platform.as_str();
                let default = languages_of(self.platform).first().copied().unwrap_or("");
                let queries = opentide_compile::rule_queries(sent, name)
                    .map_err(|error| error.to_string())?;
                let mut all = Vec::new();
                for mut query in queries {
                    query.share(&self.owned.config.exclusions, sent, name);
                    let written = query
                        .written_for(self.tenant(), self.owned.today)
                        .map_err(|findings| exclusions::described(&findings))?;
                    let language = query.language.as_deref().unwrap_or(default);
                    let mut of = one(language, query.text.clone());
                    if query.target.as_ref().is_some_and(Target::is_filters) {
                        of.beside = Some(written).filter(|written| !written.entries.is_empty());
                    } else {
                        of = excluded(of, written);
                    }
                    // The note is of a search of the query alone: a threshold is in
                    // the module's alert level, and the exclusions are in the module.
                    let notes = query.note.iter().flat_map(|note| note.split("; "));
                    of.missing.extend(
                        notes
                            .filter(|note| {
                                !note.contains("the threshold logic is not applied")
                                    && *note != "the rule's exclusions are not applied"
                            })
                            .map(|note| note.replace("filters and exclusions", "filters")),
                    );
                    of.label = query.label;
                    all.push(of);
                }
                match self.platform {
                    PlatformId::Elastic => {
                        let elastic = self.elastic(sent, missing);
                        for of in &mut all {
                            of.elastic.clone_from(&elastic);
                        }
                    }
                    PlatformId::Graylog => missing.extend(self.streams(sent)),
                    _ => {}
                }
                let macros = self.macros(sent, &all, missing);
                for of in &mut all {
                    of.macros.clone_from(&macros);
                }
                Ok(all)
            }
        }
    }

    /// The tenant's `setup`, `null` without a tenant.
    fn setup(&self) -> Json {
        self.owned
            .config
            .tenants(self.platform.as_str())
            .iter()
            .find(|tenant| Some(tenant.name.as_str()) == self.tenant)
            .map_or(Json::Null, |tenant| tenant.setup.clone())
    }

    /// What an Elastic rule says beside its query, as deploy sends it.
    fn elastic(&self, sent: &Rule, missing: &mut Vec<String>) -> Elastic {
        let null = Json::Null;
        let block = sent.block(self.platform.as_str()).unwrap_or(&null);
        let kind = block.get("type").and_then(Json::as_str).unwrap_or_default();
        let names = |of: Option<&Json>| -> Vec<String> {
            match of {
                Some(Json::Array(all)) => all.iter().map(Json::to_text).collect(),
                Some(Json::Str(one)) if !one.is_empty() => vec![one.clone()],
                _ => Vec::new(),
            }
        };
        let mut indices = Vec::new();
        // An ES|QL query names its own in `FROM`.
        if kind != "esql" {
            let view = block
                .get("data_view_id")
                .and_then(Json::as_str)
                .filter(|view| !view.is_empty());
            if let Some(view) = view {
                missing.push(format!("the indices of its data view {view:?}"));
            } else {
                indices = names(block.get("index"));
                if indices.is_empty() {
                    indices = names(self.setup().get("index"));
                }
                if indices.is_empty() {
                    missing.push(if self.tenant.is_some() {
                        "its indices, which neither the rule nor the tenant names".to_owned()
                    } else {
                        "its indices, which are the tenant's: pass --tenant".to_owned()
                    });
                }
            }
        }
        let lists = block.get("exceptions").is_some_and(|of| {
            of.get("endpoint").and_then(Json::as_bool) == Some(true)
                || of
                    .get("lists")
                    .and_then(Json::as_array)
                    .is_some_and(|all| !all.is_empty())
        });
        if lists {
            missing.push("its exception lists, whose entries are in Kibana".to_owned());
        }
        let eql = |key: &str| {
            block
                .get("eql")
                .and_then(|eql| eql.get(key))
                .and_then(Json::as_str)
                .filter(|field| !field.is_empty())
                .map(str::to_owned)
        };
        let most = match block.get("scheduling").and_then(|of| of.get("max_alerts")) {
            Some(Json::Int(most)) => u32::try_from(*most).unwrap_or(u32::MAX),
            _ => extract::ELASTIC_MAX_ALERTS,
        };
        Elastic {
            indices,
            category: eql("event_category_override"),
            timestamp: eql("timestamp_field"),
            tiebreaker: eql("tiebreaker_field"),
            // Kibana reads a page of one more than it raises, also after a
            // `LIMIT` of the query's own.
            limit: Some(most.saturating_add(1)),
        }
    }

    /// What a Graylog rule reads, which its query does not say.
    fn streams(&self, sent: &Rule) -> Option<String> {
        let filled = |of: Option<&Json>| match of {
            Some(Json::Array(all)) => !all.is_empty(),
            Some(Json::Str(one)) => !one.is_empty(),
            _ => false,
        };
        let block = sent.block(self.platform.as_str());
        let of = |key: &str| filled(block.and_then(|block| block.get(key)));
        (of("streams") || of("stream_categories") || filled(self.setup().get("streams")))
            .then(|| "the streams it reads".to_owned())
    }

    /// The macros of the Splunk tenant the rule runs on: the one asked for, or the
    /// rule's only one. A macro can say another thing on each tenant.
    fn macros(
        &self,
        sent: &Rule,
        queries: &[Asked],
        missing: &mut Vec<String>,
    ) -> Option<(Arc<MacroWorkspace>, Tenant)> {
        let called = self.platform == PlatformId::Splunk
            && queries
                .iter()
                .any(|query| !calls(query.deployed()).is_empty());
        if !called {
            return None;
        }
        let profiles = crate::queries::Profiles::install(
            self.workspace.fs().as_ref(),
            Some(self.workspace.root()),
        );
        let workspace = profiles.splunk_macros?;
        let named: Option<Vec<String>> = sent
            .block(self.platform.as_str())
            .and_then(|block| block.get("tenants"))
            .and_then(Json::as_array)
            .map(|all| all.iter().map(Json::to_text).collect());
        let tenant = match self.tenant {
            Some(name) => workspace.tenant(name).cloned(),
            None => match workspace.rule_tenants(named.as_deref()).as_slice() {
                [one] => Some((*one).clone()),
                [] => None,
                _ => {
                    missing
                        .push("its macros, which depend on the tenant: pass --tenant".to_owned());
                    None
                }
            },
        };
        tenant.map(|tenant| (workspace, tenant))
    }

    /// A Falco rule, with the macros and lists of the workspace.
    fn falco(&self, sent: &Rule, missing: &mut Vec<String>) -> Result<Asked, String> {
        let cx = self.owned.context(self.workspace.index());
        let strategy =
            opentide_compile::sysdig::strategy(&cx, sent).map_err(|error| error.reason)?;
        let rule = opentide_compile::sysdig::compile(&cx, sent, strategy, &[])
            .map_err(|error| error.reason)?;
        if rule.tuning {
            return Err(format!(
                "it tunes the Falco rule {:?}, whose condition is not in the workspace",
                rule.name
            ));
        }
        let mut falco = Definitions {
            source: rule.source,
            exceptions: rule
                .exceptions
                .iter()
                .map(opentide_compile::sysdig::exception)
                .collect(),
            ..Definitions::default()
        };
        let profiles = crate::queries::Profiles::install(
            self.workspace.fs().as_ref(),
            Some(self.workspace.root()),
        );
        if let Some(workspace) = &profiles.falco_definitions {
            define(&mut falco, workspace, self.tenant, missing);
        }
        let written = opentide_compile::sysdig::written_exclusions(&cx, sent, self.tenant())
            .map_err(|error| error.reason)?;
        Ok(Asked {
            beside: Some(written).filter(|written| !written.entries.is_empty()),
            platform: Some(self.platform),
            language: "falco".to_owned(),
            text: rule.condition.unwrap_or_default(),
            falco,
            ..Asked::default()
        })
    }
}

/// The workspace's macros and lists for `tenant`, those of every tenant without
/// one: a later entry of a name replaces the first, or is appended to it. A
/// list is given once for each entry, with all its items by then: where it was
/// defined and where it last changed decide what its items may name.
// unproved(library): the macros are a `BTreeMap` of texts, and vstd says nothing
// of the order of texts that it is read and changed by
fn define(
    of: &mut Definitions,
    workspace: &FalcoWorkspace,
    tenant: Option<&str>,
    missing: &mut Vec<String>,
) {
    for entry in workspace.definitions.iter() {
        if tenant.is_some_and(|tenant| !entry.deploys_to(tenant)) {
            continue;
        }
        let name = entry.name.clone();
        let base = match entry.kind {
            DefinitionKind::Macro => of.macros.contains_key(&name),
            DefinitionKind::List => of.lists.iter().any(|(held, _)| *held == name),
        };
        if entry.append && !base {
            missing.push(format!(
                "what {} appends to {name}, which the workspace does not define",
                entry.path
            ));
            continue;
        }
        match entry.kind {
            DefinitionKind::Macro if entry.append => {
                if let Some(text) = of.macros.get_mut(&name) {
                    text.push(' ');
                    text.push_str(&entry.condition);
                }
            }
            DefinitionKind::Macro => {
                of.macros.insert(name, entry.condition.clone());
            }
            DefinitionKind::List => {
                let mut items = match of.lists.iter().rev().find(|(held, _)| *held == name) {
                    Some((_, before)) if entry.append => before.clone(),
                    _ => Vec::new(),
                };
                items.extend(entry.items.iter().cloned());
                of.lists.push((name, items));
            }
        }
    }
}

/// `of`, with the exclusions that `written` has in the query.
fn excluded(of: Asked, written: Written) -> Asked {
    Asked {
        sent: Some(written).filter(|written| !written.entries.is_empty()),
        ..of
    }
}

/// The module of a query.
fn explain(mut asked: Asked) -> Explained {
    let none = |asked, reason| Explained {
        asked,
        module: None,
        left_out: Vec::new(),
        left_out_of_exclusions: Vec::new(),
        reason: Some(reason),
    };
    if let Some(why) = asked.without.take() {
        return none(asked, why);
    }
    let level = asked.level.take();
    let lowered = {
        let given = Given {
            platform: asked.platform.map_or("", PlatformId::as_str),
            // No file of a workspace holds a saved search: a call of one is not computed.
            cql: opentide_lower::cql::Definitions::default(),
            runs: if level.is_some() || asked.label.is_some() {
                Runs::Rule
            } else {
                Runs::Search
            },
            reads: level
                .as_ref()
                .map(|level| level.alert.columns())
                .unwrap_or_default(),
            falco: asked.falco.clone(),
            elastic: asked.elastic.clone(),
            splunk: spl::Context {
                macros: asked
                    .macros
                    .as_ref()
                    .map(|(workspace, tenant)| spl::Macros {
                        workspace,
                        tenant,
                        catalogue: &opentide_analysis::tide::splunk_macros::catalogue,
                    }),
                zone: None,
            },
        };
        language::lower(&asked.language, asked.deployed(), &given)
    };
    let lowered: Lowered = match lowered {
        Ok(lowered) => lowered,
        Err(why) => return none(asked, why.to_string()),
    };
    let (lowered, left_out_of_exclusions) = match &asked.sent {
        None => (lowered, Vec::new()),
        Some(sent) => match exclusions::named(lowered, sent) {
            Ok(named) => (named.lowered, named.left_out),
            Err(why) => return none(asked, format!("its exclusions: {why}")),
        },
    };
    let lowered = match &asked.beside {
        None => lowered,
        Some(beside) => {
            let made = if asked.platform == Some(PlatformId::Elastic) {
                let indices: Vec<&str> = asked.elastic.indices.iter().map(String::as_str).collect();
                exclusions::filtered(lowered, beside, &indices)
            } else {
                exclusions::excepted(lowered, beside, &asked.falco)
            };
            match made {
                Ok(lowered) => lowered,
                Err(why) => return none(asked, format!("its exclusions: {why}")),
            }
        }
    };
    say_boxes(&lowered, &mut asked.missing);
    let whole = level.map(|level| lowered.with_alert(level.alert));
    let module = match &whole {
        Some(Ok(module)) => module,
        Some(Err(why)) => {
            asked
                .missing
                .push(format!("when it runs and what it raises: {why}"));
            &lowered.module
        }
        None => &lowered.module,
    };
    let said = (
        module.write(),
        explain::text(module.json()),
        explain::notes(module.json()),
    );
    Explained {
        module: Some(said),
        left_out: lowered
            .left_out
            .iter()
            .map(|one| (one.at.start, one.at.end, one.because.to_owned()))
            .collect(),
        left_out_of_exclusions,
        reason: None,
        asked,
    }
}

/// Says why the whole query or a part of it is a box, each reason once.
fn say_boxes(lowered: &Lowered, missing: &mut Vec<String>) {
    if let Some(why) = &lowered.gave_up {
        missing.push(format!("the query, which is one box: {why}"));
    }
    for why in &lowered.mended {
        let says = format!("a part of the query, which is a box: {why}");
        if !missing.contains(&says) {
            missing.push(says);
        }
    }
}

/// The line and the column, both from 1 and the column in characters, of a byte
/// of a text.
fn position(text: &str, at: usize) -> (usize, usize) {
    let before = text.get(..text.floor_char_boundary(at)).unwrap_or(text);
    let line = before.matches('\n').count() + 1;
    let column = before
        .rsplit('\n')
        .next()
        .map_or(0, |last| last.chars().count());
    (line, column + 1)
}

/// The four numbers of a place, or `null`s.
fn place(text: &str, at: Option<(usize, usize)>) -> [(&'static str, Json); 4] {
    let ends = at.map(|(from, to)| (position(text, from), position(text, to)));
    let number = |of: Option<usize>| of.map_or(Json::Null, Json::from);
    [
        ("line", number(ends.map(|((line, _), _)| line))),
        ("column", number(ends.map(|((_, column), _)| column))),
        ("end_line", number(ends.map(|(_, (line, _))| line))),
        ("end_column", number(ends.map(|(_, (_, column))| column))),
    ]
}

impl Explained {
    fn to_json(&self) -> Json {
        let text = &self.asked.text;
        let placed = |at, members: Vec<(&'static str, Json)>| {
            Json::object(members.into_iter().chain(place(text, at)))
        };
        let empty = Notes::default();
        let notes = self.module.as_ref().map_or(&empty, |(_, _, notes)| notes);
        let module = self.module.as_ref().map_or(Json::Null, |(module, _, _)| {
            Json::parse(module).unwrap_or(Json::Null)
        });
        Json::object([
            (
                "platform",
                Json::opt_str(self.asked.platform.map(|id| id.as_str().to_owned())),
            ),
            ("language", Json::str(&self.asked.language)),
            ("label", Json::opt_str(self.asked.label.clone())),
            ("query", Json::str(text)),
            (
                "sent",
                Json::opt_str(self.asked.sent.as_ref().map(|sent| sent.query.clone())),
            ),
            ("exclusions", self.exclusions()),
            ("reason", Json::opt_str(self.reason.clone())),
            (
                "open",
                Json::Array(
                    notes
                        .open
                        .iter()
                        .map(|one| {
                            placed(
                                one.at,
                                vec![
                                    ("id", Json::str(&one.id)),
                                    ("reason", Json::str(&one.reason)),
                                    ("exclusion", Json::opt_str(one.exclusion.clone())),
                                ],
                            )
                        })
                        .collect(),
                ),
            ),
            (
                "not_computed",
                Json::Array(
                    notes
                        .closed
                        .iter()
                        .map(|one| {
                            placed(
                                one.at,
                                vec![
                                    ("name", Json::str(&one.name)),
                                    ("why", Json::str(&one.why)),
                                    ("conversion", Json::Bool(one.conversion)),
                                    ("exclusion", Json::opt_str(one.exclusion.clone())),
                                ],
                            )
                        })
                        .collect(),
                ),
            ),
            (
                "limits",
                Json::Array(
                    notes
                        .added
                        .iter()
                        .map(|one| {
                            placed(
                                one.at,
                                vec![
                                    ("of", Json::str(&one.of)),
                                    ("value", Json::str(&one.value)),
                                    ("from", Json::str(&one.from)),
                                    ("exclusion", Json::opt_str(one.exclusion.clone())),
                                ],
                            )
                        })
                        .collect(),
                ),
            ),
            (
                "left_out",
                Json::Array(
                    self.left_out
                        .iter()
                        .map(|(from, to, reason)| {
                            placed(Some((*from, *to)), vec![("reason", Json::str(reason))])
                        })
                        .collect(),
                ),
            ),
            (
                "missing",
                Json::Array(self.asked.missing.iter().map(Json::str).collect()),
            ),
            ("module", module),
        ])
    }

    /// The exclusions that deploy adds to the query or sends beside it.
    fn exclusions(&self) -> Json {
        let written = self.asked.sent.iter().chain(&self.asked.beside);
        let entries = written.flat_map(|written| &written.entries);
        Json::Array(
            entries
                .map(|(home, name)| {
                    let left_out = self.left_out_of_exclusions.iter();
                    let of = if *home == exclusions::RULE_SOURCE {
                        "rule"
                    } else {
                        "workspace"
                    };
                    Json::object([
                        ("name", Json::str(name)),
                        ("from", Json::str(of)),
                        (
                            "left_out",
                            Json::Array(
                                left_out
                                    .filter(|(of, _)| of == name)
                                    .map(|(_, why)| Json::str(*why))
                                    .collect(),
                            ),
                        ),
                    ])
                })
                .collect(),
        )
    }

    /// What it is, in one line.
    fn title(&self) -> String {
        let mut title = self
            .asked
            .platform
            .map_or(String::new(), |id| format!("{} · ", id.as_str()));
        title.push_str(&self.asked.language);
        if let Some(label) = &self.asked.label {
            let _ = write!(title, " · {label}");
        }
        title
    }

    /// As text: what an author cannot see in the query, then what it does.
    fn page(&self) -> String {
        let text = &self.asked.text;
        let at = |at: Option<(usize, usize)>| {
            at.map_or(String::new(), |(from, _)| {
                let (line, column) = position(text, from);
                format!(" ({line}:{column})")
            })
        };
        let by = |at_: Option<(usize, usize)>, exclusion: &Option<String>| match exclusion {
            Some(name) => format!(" (exclusion {name})"),
            None => at(at_),
        };
        let mut page = format!("{}\n", self.title());
        let mut part = |head: &str, lines: Vec<String>| {
            if !lines.is_empty() {
                let _ = writeln!(page, "\n{head}");
                for line in lines {
                    let _ = writeln!(page, "  {line}");
                }
            }
        };
        if let Some(reason) = &self.reason {
            part("No module", vec![reason.clone()]);
            return page;
        }
        let Some((_, module, notes)) = &self.module else {
            return page;
        };
        part(
            "Not known: the vendor does not say",
            notes
                .open
                .iter()
                .map(|one| format!("{}: {}{}", one.id, one.reason, by(one.at, &one.exclusion)))
                .collect(),
        );
        let (typed, closed): (Vec<_>, Vec<_>) = notes.closed.iter().partition(|of| of.conversion);
        let mut lines: Vec<String> = closed
            .iter()
            .map(|one| {
                format!(
                    "{}: {}{}",
                    one.name,
                    why(&one.why),
                    by(one.at, &one.exclusion)
                )
            })
            .collect();
        if !typed.is_empty() {
            lines.push(format!(
                "{} as another type, where the value has a form that opentide does not convert",
                super::counted(typed.len(), "column read").replace("column reads", "columns read")
            ));
        }
        part("Not computed: the result depends on it", lines);
        part(
            "Limits that the query does not write",
            notes
                .added
                .iter()
                .map(|one| {
                    let from = if one.from == "engine" {
                        "the engine's, which cannot be changed"
                    } else {
                        "the default"
                    };
                    format!(
                        "{}: {}, {from}{}",
                        one.of,
                        one.value,
                        by(one.at, &one.exclusion)
                    )
                })
                .collect(),
        );
        part(
            "Left out of the module",
            self.left_out
                .iter()
                .map(|(from, to, reason)| format!("{reason}{}", at(Some((*from, *to)))))
                .chain(
                    self.left_out_of_exclusions
                        .iter()
                        .map(|(name, why)| format!("{why} (exclusion {name})")),
                )
                .collect(),
        );
        part("Not said of the rule", self.asked.missing.clone());
        part(
            "What it does",
            module.trim_end().lines().map(str::to_owned).collect(),
        );
        page
    }
}

/// A box's `why`, in words.
fn why(of: &str) -> &str {
    match of {
        "closed" => "only the vendor knows what it gives",
        "unresolved" => "its definition is not in the workspace",
        "unsupported" => "the module cannot say it",
        "dynamic" => "it is known only when the query runs",
        other => other,
    }
}

fn report(rule: Option<&Rule>, all: &[Explained], terminal: &Terminal) -> Report {
    let explained = all.iter().filter(|one| one.module.is_some()).count();
    let data = Object::from([
        (
            "rule".to_owned(),
            rule.map_or(Json::Null, |rule| {
                Json::object([
                    ("uuid", Json::str(&rule.uuid)),
                    ("name", Json::str(&rule.name)),
                ])
            }),
        ),
        (
            "queries".to_owned(),
            Json::Array(all.iter().map(Explained::to_json).collect()),
        ),
    ]);
    let mut report = if explained == 0 {
        let reason = all
            .iter()
            .find_map(|one| one.reason.clone())
            .unwrap_or_default();
        let failure = Failure::new(super::COMMAND_FAILED, reason);
        let mut report = Report::failed(COMMAND, ExitCode::Failure, failure);
        report.outcome.data = data;
        report
    } else {
        Report::completed(COMMAND, data)
    };
    if explained > 0 {
        report.outcome.status = Status::Completed;
        report.outcome.message = format!(
            "{} of {} explained",
            explained,
            super::counted(all.len(), "query").replace("querys", "queries")
        );
        report.body_only = terminal.text();
    }
    report.outcome.summary = Object::from([
        ("queries".to_owned(), Json::from(all.len())),
        ("explained".to_owned(), Json::from(explained)),
    ]);
    if terminal.text() && explained > 0 {
        let mut text = rule.map_or_else(String::new, |rule| format!("{}\n\n", rule.name));
        let pages: Vec<String> = all.iter().map(Explained::page).collect();
        text.push_str(&pages.join("\n"));
        report.body.push(Block::Raw(text));
    }
    report
}

#[cfg(test)]
mod tests {
    use opentide_compile::backtest::schedule::Clock;
    use opentide_core::sysdig::{Definition, DefinitionKind, FalcoWorkspace};
    use opentide_lower::alert::{Alert, Schedule, Unit, When};
    use opentide_lower::explain::Closed;

    use super::*;
    use crate::mode::Mode;

    /// `explain query` with these options, its stdin being `stdin`.
    fn ran(args: &Args, stdin: &dyn Fn() -> std::io::Result<String>) -> Report {
        let env = Env::from_pairs(Vec::<(String, String)>::new());
        let terminal = Terminal::plain(Mode::Json);
        let cwd = tempfile::tempdir().unwrap();
        run(
            args,
            &Context {
                repo: None,
                env: &env,
                cwd: cwd.path(),
                terminal: &terminal,
                stdin,
            },
        )
    }

    /// The failure's code, argument and message, and the exit code.
    fn refused(report: &Report) -> (ExitCode, &str, &str, &str) {
        let failure = report.outcome.failure.as_ref().unwrap();
        (
            report.outcome.exit_code,
            &failure.code,
            failure.argument.as_deref().unwrap_or_default(),
            &failure.message,
        )
    }

    /// A query on `sentinel`, or on none.
    fn query(text: &str) -> Args {
        Args {
            query: Some(text.to_owned()),
            platform: Some("sentinel".to_owned()),
            ..Args::default()
        }
    }

    #[test]
    fn a_context_is_shown_by_where_it_runs_and_not_by_its_environment() {
        let env = Env::from_pairs([("TOKEN", "secret")]);
        let terminal = Terminal::plain(Mode::Json);
        let cx = Context {
            repo: Some("x"),
            env: &env,
            cwd: Path::new("/w"),
            terminal: &terminal,
            stdin: &|| Ok(String::new()),
        };
        assert_eq!(
            format!("{cx:?}"),
            r#"Context { repo: Some("x"), cwd: "/w", .. }"#
        );
    }

    #[test]
    fn a_query_of_a_dash_is_read_from_stdin() {
        let report = ran(&query("-"), &|| Ok("SigninLogs | take 5\n".to_owned()));
        let Some(Json::Array(queries)) = report.outcome.data.get("queries") else {
            panic!("{:?}", report.outcome);
        };
        assert_eq!(
            queries[0].get("query").and_then(Json::as_str),
            Some("SigninLogs | take 5")
        );

        let report = ran(&query("-"), &|| Err(std::io::Error::other("broken")));
        assert_eq!(
            refused(&report),
            (
                ExitCode::Usage,
                code::USAGE_INVALID_VALUE,
                "QUERY",
                "cannot read the query from stdin: broken"
            )
        );
    }

    #[test]
    fn a_plugins_platform_has_no_module() {
        let args = Args {
            platform: Some("acme".to_owned()),
            ..query("a")
        };
        assert_eq!(
            refused(&ran(&args, &|| Ok(String::new()))),
            (
                ExitCode::Usage,
                code::USAGE_INVALID_VALUE,
                "--platform",
                "acme is a plugin's platform: opentide has no module for its queries"
            )
        );
    }

    #[test]
    fn a_query_files_name_says_its_language_and_one_the_platform_does_not_take_is_refused() {
        let cwd = tempfile::tempdir().unwrap();
        std::fs::write(cwd.path().join("q.spl"), "index=main").unwrap();
        let args = Args {
            platform: Some("sentinel".to_owned()),
            query_file: Some("q.spl".to_owned()),
            ..Args::default()
        };
        let env = Env::from_pairs(Vec::<(String, String)>::new());
        let report = run(
            &args,
            &Context {
                repo: None,
                env: &env,
                cwd: cwd.path(),
                terminal: &Terminal::plain(Mode::Json),
                stdin: &|| Ok(String::new()),
            },
        );
        assert_eq!(
            refused(&report),
            (
                ExitCode::Usage,
                code::USAGE_INVALID_VALUE,
                "--query-file",
                "sentinel: kql; not spl"
            )
        );
    }

    /// The page of a query given as text.
    fn page(language: &str, text: &str) -> String {
        explain(Asked {
            language: language.to_owned(),
            text: text.to_owned(),
            ..Asked::default()
        })
        .page()
    }

    #[test]
    fn a_page_says_each_thing_it_does_not_compute_and_each_limit_at_its_place() {
        for (language, text, line) in [
            (
                "kql",
                "T | where tolong(x) > 5",
                "  1 column read as another type, where the value has a form that opentide does \
                 not convert\n",
            ),
            (
                "kql",
                "T | where tostring(x) == 'a' and toint(y) == 2",
                "  2 columns read as another type, where the value has a form that opentide does \
                 not convert\n",
            ),
            (
                "kql",
                "T | summarize make_set(x) by y",
                "  set max: 1048576, the default (1:15)\n",
            ),
            (
                "spl",
                "index=main | map search=\"search x\"",
                "  map: it is known only when the query runs (1:14)\n",
            ),
            (
                "cql",
                "callFunction(\"lower\", field=a)",
                "  callFunction: it is known only when the query runs (1:1)\n",
            ),
        ] {
            let page = page(language, text);
            assert!(page.contains(line), "{text}: {page}");
        }
    }

    #[test]
    fn a_box_of_an_exclusion_is_placed_by_the_exclusions_name() {
        let explained = Explained {
            asked: Asked {
                platform: Some(PlatformId::Sentinel),
                language: "kql".to_owned(),
                label: Some("x".to_owned()),
                text: "T".to_owned(),
                ..Asked::default()
            },
            module: Some((
                String::new(),
                String::new(),
                Notes {
                    closed: vec![Closed {
                        name: "f".to_owned(),
                        why: "closed".to_owned(),
                        conversion: false,
                        at: None,
                        exclusion: Some("lab".to_owned()),
                    }],
                    ..Notes::default()
                },
            )),
            left_out: Vec::new(),
            left_out_of_exclusions: Vec::new(),
            reason: None,
        };
        assert_eq!(
            explained.page(),
            "sentinel · kql · x\n\nNot computed: the result depends on it\n  f: only the vendor \
             knows what it gives (exclusion lab)\n"
        );
    }

    #[test]
    fn why_a_box_is_one_is_said_in_words() {
        for (of, says) in [
            ("closed", "only the vendor knows what it gives"),
            ("unresolved", "its definition is not in the workspace"),
            ("unsupported", "the module cannot say it"),
            ("dynamic", "it is known only when the query runs"),
            ("new", "new"),
        ] {
            assert_eq!(why(of), says);
        }
    }

    #[test]
    fn an_alert_level_that_the_module_does_not_take_is_said_and_the_query_is_explained() {
        let asked = Asked {
            language: "kql".to_owned(),
            text: "T | where a == 1".to_owned(),
            level: Some(extract::Level::new(
                Alert::new(Schedule::new(When::Stream, None), Unit::Group(Vec::new())),
                Clock::Event,
            )),
            ..Asked::default()
        };
        let explained = explain(asked);
        assert_eq!(
            explained.asked.missing,
            ["when it runs and what it raises: one term at least is expected"]
        );
        assert!(explained.module.is_some());
    }

    #[test]
    fn the_workspaces_definitions_are_those_of_the_tenant_each_appended_to_its_base() {
        let entry = |kind, name: &str, append, text: &str, tenant: &str| Definition {
            kind,
            name: name.to_owned(),
            append,
            condition: match kind {
                DefinitionKind::Macro => text.to_owned(),
                DefinitionKind::List => String::new(),
            },
            items: match kind {
                DefinitionKind::Macro => Vec::new(),
                DefinitionKind::List => vec![text.to_owned()],
            },
            tenants: vec![tenant.to_owned()],
            path: "platforms/sysdig.toml".to_owned(),
        };
        let (of_macro, of_list) = (DefinitionKind::Macro, DefinitionKind::List);
        let workspace = FalcoWorkspace {
            definitions: vec![
                entry(of_macro, "shell", false, "old", "lab"),
                entry(of_macro, "shell", false, "proc.name = sh", "lab"),
                entry(of_macro, "shell", true, "or proc.name = bash", "lab"),
                entry(of_macro, "shell", true, "or proc.name = soc", "soc"),
                entry(of_list, "tools", false, "nc", "lab"),
                entry(of_list, "tools", true, "socat", "lab"),
                entry(of_list, "others", true, "x", "lab"),
                entry(of_macro, "tools", true, "or x", "lab"),
            ]
            .into(),
            tenants: vec!["lab".to_owned(), "soc".to_owned()],
        };
        let mut of = Definitions::default();
        let mut missing = Vec::new();
        define(&mut of, &workspace, Some("lab"), &mut missing);
        assert_eq!(
            of.macros.into_iter().collect::<Vec<_>>(),
            [(
                "shell".to_owned(),
                "proc.name = sh or proc.name = bash".to_owned()
            )]
        );
        // The list's first definition and, after its append, all its items.
        assert_eq!(
            of.lists,
            [
                ("tools".to_owned(), vec!["nc".to_owned()]),
                (
                    "tools".to_owned(),
                    vec!["nc".to_owned(), "socat".to_owned()]
                )
            ]
        );
        // A list is no base for a macro of its name, and a macro none for a list.
        assert_eq!(
            missing,
            [
                "what platforms/sysdig.toml appends to others, which the workspace does not define",
                "what platforms/sysdig.toml appends to tools, which the workspace does not define",
            ]
        );

        // Without a tenant, those of every tenant.
        let mut of = Definitions::default();
        define(&mut of, &workspace, None, &mut Vec::new());
        assert_eq!(
            of.macros["shell"],
            "proc.name = sh or proc.name = bash or proc.name = soc"
        );
    }
}
