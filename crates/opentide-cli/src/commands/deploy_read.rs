//! `deploy --dry-run` with a tenant's credentials (#3437;
//! microsoft-defender-1.5, Dry run): each Microsoft Defender rule the plan
//! would write is read (`GET`, never a write) and its row says what a real
//! run would do: `create`, `update` or `disable` with the paths that differ
//! (`changed`), `unchanged`, or `absent`. A tenant whose `setup` names an
//! unset `$NAME` is not read: the plan stays offline, as the warning about
//! the unset variables says. A read that fails warns
//! `microsoft_defender_rule_unread` and leaves its row as it was.

use std::collections::HashMap;
use std::sync::Arc;

use opentide_compile::plan;
use opentide_connectors::connector::{DeployError, Deployer, TenantContext};
use opentide_connectors::credentials::Mode;
use opentide_connectors::microsoft_defender::{self, Deployed, MicrosoftDefender, Sent};
use opentide_connectors::token::{Clock, TokenCache};
use opentide_schema::platforms::PlatformKey;
use tokio_util::sync::CancellationToken;

use super::deploy::{Context, DryRun};
use crate::json::{Json, Object};

/// The warning code of a rule a dry run with credentials could not read.
pub const RULE_UNREAD: &str = "microsoft_defender_rule_unread";

/// One rule a tenant's dry run reads: its row in `changes`, its Defender
/// rule id and the update body the plan shows for the tenant.
#[derive(Clone, Debug, PartialEq)]
pub(crate) struct Read {
    /// The row's index in `changes`.
    pub row: usize,
    /// `opentide-<uuid>`.
    pub id: String,
    /// The `PATCH` body a real run compares with the stored rule.
    pub body: Json,
    /// A DISABLEMENT: a `404` is `absent`, a difference `disable`.
    pub disabling: bool,
}

/// The rules of *changes* a dry run reads on Defender's tenant *tenant*:
/// each row of an active status (`upsert`) or a DISABLEMENT (`disable`) the
/// plan sends there whose `PATCH` the payloads show; never a DELETION, a
/// retirement, or a rule that does not compile.
pub(crate) fn reads(changes: &[Json], payloads: Option<&Json>, tenant: &str) -> Vec<Read> {
    let text = |row: &Json, key: &str| row.get(key).and_then(Json::as_str).map(str::to_owned);
    let shown = shown_by_rule(payloads);
    let mut found = Vec::new();
    for (index, row) in changes.iter().enumerate() {
        if text(row, "platform").as_deref() != Some(microsoft_defender::PLATFORM)
            || text(row, "tenant").as_deref() != Some(tenant)
            || row.get("fails") == Some(&Json::Bool(true))
        {
            continue;
        }
        let disabling = match text(row, "action").as_deref() {
            Some("upsert") => false,
            Some("disable") => true,
            _ => continue,
        };
        let Some(uuid) = text(row, "uuid") else {
            continue;
        };
        let canonical = opentide_compile::rule::canonical_uuid(&uuid);
        let Some(body) = shown
            .get(&canonical)
            .and_then(|entry| patch_body(entry, tenant))
        else {
            continue;
        };
        found.push(Read {
            row: index,
            id: opentide_compile::microsoft_defender::rule_id_of(&uuid),
            body,
            disabling,
        });
    }
    found
}

/// The rules *payloads* show for Defender, by canonical UUID, the first of
/// each: read once, as every row of a plan asks for its own.
fn shown_by_rule(payloads: Option<&Json>) -> HashMap<String, &Json> {
    let mut shown = HashMap::new();
    if let Some(Json::Array(entries)) =
        payloads.and_then(|payloads| payloads.get(microsoft_defender::PLATFORM))
    {
        for entry in entries {
            if let Some(uuid) = entry.get("uuid").and_then(Json::as_str) {
                shown
                    .entry(opentide_compile::rule::canonical_uuid(uuid))
                    .or_insert(entry);
            }
        }
    }
    shown
}

/// The body of the `PATCH` a rule's payload *entry* shows on *tenant*: the
/// update a real run compares with the stored rule.
fn patch_body(entry: &Json, tenant: &str) -> Option<Json> {
    let Some(Json::Array(writes)) = entry.get("bodies")?.get(tenant) else {
        return None;
    };
    writes
        .iter()
        .find(|write| write.get("method").and_then(Json::as_str) == Some("PATCH"))?
        .get("body")
        .cloned()
}

/// The row of a rule read as *deployed*: `outcome`, and `changed` when a
/// write would replace something.
pub(crate) fn with_outcome(row: &Json, deployed: &Deployed) -> Json {
    let Json::Object(members) = row else {
        return row.clone();
    };
    let mut members = members.clone();
    let outcome = match deployed.sent {
        Sent::Created => "create",
        Sent::Updated if row.get("action").and_then(Json::as_str) == Some("disable") => "disable",
        Sent::Updated => "update",
        Sent::Unchanged => "unchanged",
        Sent::Absent => "absent",
        // A read never deletes.
        Sent::Deleted => return Json::Object(members),
    };
    members.insert("outcome".to_owned(), Json::str(outcome));
    if !deployed.changed.is_empty() {
        members.insert(
            "changed".to_owned(),
            Json::Array(deployed.changed.iter().map(Json::str).collect()),
        );
    }
    Json::Object(members)
}

/// The warning of a read that failed.
pub(crate) fn unread(message: &str) -> String {
    format!("{RULE_UNREAD}: {message}; the plan shows the write without what it would change")
}

/// The warning of a tenant whose sign-in failed: none of its rules is read.
pub(crate) fn unread_tenant(tenant: &str, message: &str) -> String {
    format!(
        "{RULE_UNREAD}: could not sign in to Microsoft Defender tenant '{tenant}' to read its \
         rules: {message}; the plan shows the writes without what they would change"
    )
}

/// What reading one tenant's rules gave: each read rule's row index and
/// outcome, and the warnings.
#[derive(Debug, Default)]
pub(crate) struct Tenant {
    /// `(row, outcome)` of each rule read.
    pub read: Vec<(usize, Deployed)>,
    /// `microsoft_defender_rule_unread` warnings, in order.
    pub warnings: Vec<String>,
}

/// The tokens of a dry run's read pass, on *clock*: one sign-in, kept for the
/// whole pass. The pass reads one tenant for a few seconds, so it never asks
/// for a new token ahead of the old one's expiry
/// ([`TokenCache::without_refresh`]). A token the tenant refuses is another
/// matter: a `401` forgets it and signs in again once, then resends the
/// request ([`TokenCache::send`]). A deploy's connector keeps the default
/// cache, which refreshes a long run's token ahead of its end.
pub(crate) fn pass_tokens(clock: Clock) -> Arc<TokenCache> {
    Arc::new(TokenCache::with_clock(clock).without_refresh())
}

/// Reads *rules* on the tenant of *cx*: its sign-in, then one `GET` each, the
/// pass's tokens timed by *clock*.
pub(crate) async fn read_tenant(cx: TenantContext<'_>, rules: &[Read], clock: Clock) -> Tenant {
    read_with(
        &MicrosoftDefender::with_tokens(pass_tokens(clock)),
        cx,
        rules,
    )
    .await
}

/// [`read_tenant`] on *connector*.
async fn read_with(connector: &MicrosoftDefender, cx: TenantContext<'_>, rules: &[Read]) -> Tenant {
    let mut done = Tenant::default();
    if let Err(error) = Deployer::open(connector, cx).await {
        done.warnings
            .push(unread_tenant(&cx.tenant.label.tenant, &message(&error)));
        return done;
    }
    for rule in rules {
        match connector
            .preview(cx, &rule.id, &rule.body, rule.disabling)
            .await
        {
            Ok(deployed) => done.read.push((rule.row, deployed)),
            Err(error) => done.warnings.push(unread(&message(&error))),
        }
    }
    done
}

/// A failure's message, with the connector's when it has one.
fn message(error: &DeployError) -> String {
    error.failure.message.clone()
}

/// The dry run's Defender rows, read on each tenant whose credentials are
/// set (microsoft-defender-1.5, Dry run).
pub(crate) fn with_stored(dry: &mut DryRun, cx: &Context<'_>, owned: &opentide_compile::Owned) {
    if !dry.outcome.ok() {
        return;
    }
    // A `$NAME` unset: no credentials, no call (the plan says which), and
    // nothing of the plan is read for it.
    let is_set = |name: &str| cx.env.get(name).is_some();
    let tenants: Vec<_> = plan::tenants(
        &owned.config,
        &PlatformKey::new(microsoft_defender::PLATFORM),
    )
    .iter()
    .filter(|tenant| {
        let pair = [(microsoft_defender::PLATFORM, tenant.name.as_str())];
        plan::unset_variables(&owned.config, &pair, &is_set).is_empty()
    })
    .collect();
    if tenants.is_empty() {
        return;
    }
    let Some(Json::Array(mut changes)) = dry.result.get("changes").cloned() else {
        return;
    };
    let payloads = dry.result.get("payloads");
    let environment = opentide_connectors::Environment::from_pairs(cx.env.iter());
    let mut touched = false;
    for tenant in tenants {
        let rules = reads(&changes, payloads, &tenant.name);
        if rules.is_empty() {
            continue;
        }
        let empty = Object::new();
        let setup = match &tenant.setup {
            Json::Object(setup) => setup,
            _ => &empty,
        };
        let read = match opentide_connectors::deploy_connection(
            microsoft_defender::PLATFORM,
            &tenant.name,
            setup,
            &environment,
            Mode::Required,
            cx.proxy,
        ) {
            Ok((connected, http)) => {
                let cancel = CancellationToken::new();
                let context = TenantContext {
                    tenant: &connected,
                    http: &http,
                    cancel: &cancel,
                };
                opentide_connectors::runtime::block_on(read_tenant(
                    context,
                    &rules,
                    Arc::new(std::time::Instant::now),
                ))
                .unwrap_or_else(|error| Tenant {
                    read: Vec::new(),
                    warnings: vec![unread_tenant(&tenant.name, &error.to_string())],
                })
            }
            Err(error) => Tenant {
                read: Vec::new(),
                warnings: vec![unread_tenant(&tenant.name, &error.to_string())],
            },
        };
        for (row, deployed) in &read.read {
            if let Some(slot) = changes.get_mut(*row) {
                *slot = with_outcome(slot, deployed);
                touched = true;
            }
        }
        dry.warnings.extend(read.warnings);
    }
    if !touched {
        return;
    }
    let changes = Json::Array(changes);
    dry.outcome
        .data
        .insert("changes".to_owned(), changes.clone());
    if let Json::Object(members) = &mut dry.result {
        members.insert("changes".to_owned(), changes);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn json(text: &str) -> Json {
        Json::parse(text).unwrap_or(Json::Null)
    }

    const UUID: &str = "00000000-0000-4000-8047-0000000000d2";

    /// The pass `dry-run-defender-read` records: one sign-in, then these
    /// seven rules' `GET`s (`d5` is a deletion, not read).
    fn recorded_rules() -> Vec<Read> {
        [1, 2, 3, 4, 6, 7, 8]
            .into_iter()
            .map(|n| Read {
                row: n,
                id: format!("opentide-00000000-0000-4000-8047-0000000000d{n}"),
                body: Json::Object(Object::new()),
                disabling: false,
            })
            .collect()
    }

    /// What a replayed pass did.
    struct Replay {
        /// The requests that are not the recording's (`Mismatch::index`).
        mismatches: Vec<usize>,
        /// The methods of the requests the tenant received, in order.
        methods: Vec<String>,
        /// The rules read.
        read: usize,
        /// The pass's warnings.
        warnings: Vec<String>,
    }

    impl Replay {
        /// Sign-ins: the token `POST`s the tenant received.
        fn sign_ins(&self) -> usize {
            self.methods.iter().filter(|m| *m == "POST").count()
        }
    }

    /// The recorded cassette.
    fn recorded() -> opentide_cassette::Cassette {
        let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../../tests/cassettes/golden/dry-run-defender-read.json");
        opentide_cassette::Cassette::parse(&std::fs::read_to_string(path).unwrap()).unwrap()
    }

    /// *cassette* replayed through the pass of [`read_tenant`] timed by
    /// *clock*, or, with *refreshing*, through a connector on a cache that
    /// refreshes its token (what a deploy's connector keeps).
    fn replayed(
        cassette: opentide_cassette::Cassette,
        rules: &[Read],
        clock: Clock,
        refreshing: bool,
    ) -> Replay {
        let proxy = opentide_cassette::Proxy::start(
            opentide_cassette::Mode::Replay { cassette },
            opentide_cassette::Redaction::default(),
        )
        .unwrap();
        let mut ca = tempfile::NamedTempFile::new().unwrap();
        std::io::Write::write_all(&mut ca, proxy.ca_pem().as_bytes()).unwrap();
        let environment = opentide_connectors::Environment::from_pairs(
            proxy.client_env(ca.path().to_str().unwrap()),
        )
        .with("DEFENDER_CLIENT_SECRET", "golden-stand-in-credential");
        let setup: Object = toml::from_str(
            "tenant_id = \"00000000-0000-4000-8000-00000000de1d\"\n\
             client_id = \"00000000-0000-4000-8000-00000000c11d\"\n\
             client_secret = \"$DEFENDER_CLIENT_SECRET\"\n",
        )
        .unwrap();
        let (tenant, http) = opentide_connectors::deploy_connection(
            microsoft_defender::PLATFORM,
            "lab",
            &setup,
            &environment,
            Mode::Required,
            None,
        )
        .unwrap();
        let cancel = CancellationToken::new();
        let cx = TenantContext {
            tenant: &tenant,
            http: &http,
            cancel: &cancel,
        };
        let read = if refreshing {
            let connector = MicrosoftDefender::with_tokens(Arc::new(TokenCache::with_clock(clock)));
            opentide_connectors::runtime::block_on(read_with(&connector, cx, rules)).unwrap()
        } else {
            opentide_connectors::runtime::block_on(read_tenant(cx, rules, clock)).unwrap()
        };
        Replay {
            mismatches: proxy.verify().iter().map(|m| m.index).collect(),
            methods: proxy.requests().into_iter().map(|r| r.method).collect(),
            read: read.read.len(),
            warnings: read.warnings,
        }
    }

    /// A clock that moves 1,000 s each time it is read: far past a token's
    /// `expires_in` of 3,599 s less the 300 s margin within a pass of seven
    /// reads, and the same every run.
    fn racing_clock() -> Clock {
        let base = std::time::Instant::now();
        let reads = std::sync::atomic::AtomicU64::new(0);
        Arc::new(move || {
            let n = reads.fetch_add(1, std::sync::atomic::Ordering::SeqCst);
            base + std::time::Duration::from_secs(1000 * n)
        })
    }

    /// A pass signs in once, however the clock runs: on a cache that
    /// refreshes this clock sends a second token `POST` in the middle of the
    /// pass (#3749). It calls [`read_tenant`], so going back to a default
    /// cache there fails this test. The recorded pass is replayed whole, so
    /// any other request is a mismatch.
    #[test]
    fn a_read_pass_signs_in_once_whatever_the_clock_does() {
        let replay = replayed(recorded(), &recorded_rules(), racing_clock(), false);
        assert_eq!(replay.mismatches, Vec::<usize>::new());
        assert_eq!(replay.sign_ins(), 1);
        assert_eq!(replay.methods.len(), 8);
        assert_eq!(replay.read, 7);
    }

    /// The same pass on a cache that refreshes (what a deploy's connector
    /// keeps) signs in again mid-pass: the known-bad input beside the good one.
    #[test]
    fn the_same_pass_on_a_cache_that_refreshes_signs_in_again() {
        let replay = replayed(recorded(), &recorded_rules(), racing_clock(), true);
        // However many times the cache reads its clock, it signs in again.
        assert!(replay.sign_ins() > 1, "{:?}", replay.methods);
        assert!(!replay.mismatches.is_empty());
    }

    /// A token the tenant refuses is replaced whatever the pass's cache does
    /// about expiry: the `401` on a `GET` signs in once more and resends it.
    #[test]
    fn a_401_on_a_read_signs_in_once_more_and_resends_the_request() {
        let recorded = recorded();
        let (token, first) = (
            recorded.interactions[0].clone(),
            recorded.interactions[1].clone(),
        );
        let mut refused = first.clone();
        refused.response.status = 401;
        refused.response.body = opentide_cassette::cassette::Body::Text(
            r#"{"error":{"code":"REDACTED","message":"The token expired."}}"#.to_owned(),
        );
        let cassette = opentide_cassette::Cassette::new(
            &recorded.scenario,
            recorded.recorded_from.clone(),
            vec![token.clone(), refused, token, first],
        );
        let rules = &recorded_rules()[..1];
        let replay = replayed(cassette, rules, Arc::new(std::time::Instant::now), false);
        assert_eq!(replay.methods, ["POST", "GET", "POST", "GET"]);
        assert_eq!(replay.mismatches, Vec::<usize>::new());
        assert_eq!(replay.warnings, Vec::<String>::new());
        assert_eq!(replay.read, 1);
    }

    fn changes() -> Vec<Json> {
        let row = |uuid: &str, action: &str, platform: &str, tenant: &str| {
            json(&format!(
                r#"{{"action":"{action}","name":"r","platform":"{platform}","status":"S","tenant":"{tenant}","uuid":"{uuid}"}}"#
            ))
        };
        vec![
            row(UUID, "upsert", "microsoft_defender", "lab"),
            row(UUID, "upsert", "microsoft_defender", "prod"),
            row(UUID, "delete", "microsoft_defender", "lab"),
            row(UUID, "upsert", "sentinel", "lab"),
            row(
                "00000000-0000-4000-8047-0000000000d4",
                "disable",
                "microsoft_defender",
                "lab",
            ),
            row(
                "00000000-0000-4000-8047-0000000000d9",
                "upsert",
                "microsoft_defender",
                "lab",
            ),
        ]
    }

    fn payloads() -> Json {
        json(&format!(
            r#"{{"microsoft_defender":[
                {{"uuid":"{}","bodies":{{"lab":[{{"method":"PATCH","url":"u","body":{{"status":"enabled"}}}}],"prod":[]}}}},
                {{"uuid":"00000000-0000-4000-8047-0000000000d4","bodies":{{"lab":[{{"method":"PATCH","url":"u","body":{{"status":"disabled"}}}}]}}}}
            ]}}"#,
            UUID.to_uppercase()
        ))
    }

    /// Only the tenant's active and disabled Defender rows with a `PATCH`
    /// are read: not a DELETION, not another platform's, not another
    /// tenant's, not one whose payload has no write.
    #[test]
    fn a_tenant_reads_its_upserts_and_disablements() {
        let payloads = payloads();
        let found = reads(&changes(), Some(&payloads), "lab");
        assert_eq!(
            found,
            [
                Read {
                    row: 0,
                    id: format!("opentide-{UUID}"),
                    body: json(r#"{"status":"enabled"}"#),
                    disabling: false,
                },
                Read {
                    row: 4,
                    id: "opentide-00000000-0000-4000-8047-0000000000d4".to_owned(),
                    body: json(r#"{"status":"disabled"}"#),
                    disabling: true,
                },
            ]
        );
        assert_eq!(reads(&changes(), Some(&payloads), "prod"), []);
        assert_eq!(reads(&changes(), None, "lab"), []);
        let mut failing = changes();
        if let Json::Object(members) = &mut failing[0] {
            members.insert("fails".to_owned(), Json::Bool(true));
        }
        assert_eq!(reads(&failing, Some(&payloads), "lab").len(), 1);
        // A row that names no rule is passed over, and the rows after it
        // are still read.
        let mut unnamed = changes();
        if let Json::Object(members) = &mut unnamed[0] {
            members.shift_remove("uuid");
        }
        let found = reads(&unnamed, Some(&payloads), "lab");
        assert_eq!(found.iter().map(|read| read.row).collect::<Vec<_>>(), [4]);
        // A payload that shows nothing for the row's tenant.
        let elsewhere = json(&format!(
            r#"[{{"action":"upsert","platform":"microsoft_defender","tenant":"gone","uuid":"{UUID}"}}]"#
        ));
        let Json::Array(elsewhere) = elsewhere else {
            panic!("an array of rows");
        };
        assert_eq!(reads(&elsewhere, Some(&payloads), "gone"), []);
    }

    /// The configuration of a workspace whose Defender configuration file
    /// holds *tenants*.
    fn owned_with(tenants: &str) -> opentide_compile::Owned {
        use opentide_workspace::{FileSystem, MemoryFs, Options, RootOptions, Workspace};
        let fs = Arc::new(MemoryFs::new());
        fs.create_dir("/ws/.opentide/configurations/platforms");
        fs.write(
            "/ws/.opentide/configurations/platforms/microsoft_defender.toml",
            format!("[platform]\nenabled = true\n\n{tenants}"),
        );
        let workspace = Workspace::open(
            fs as Arc<dyn FileSystem>,
            Options {
                roots: RootOptions {
                    repo: Some("/ws".into()),
                    cwd: "/ws".into(),
                    ..RootOptions::default()
                },
            },
        )
        .unwrap();
        opentide_compile::Owned::new(
            &opentide_schema::vocab::Vocabularies::bundled(),
            &workspace.configuration().resolved,
        )
        .unwrap()
    }

    /// A tenant *name* whose `setup` is complete, its secret in
    /// `$DEFENDER_CLIENT_SECRET`.
    fn signed_tenant(name: &str) -> String {
        format!(
            "[[tenants]]\nname = \"{name}\"\n[tenants.setup]\n\
             tenant_id = \"00000000-0000-4000-8000-00000000de1d\"\n\
             client_id = \"00000000-0000-4000-8000-00000000c11d\"\n\
             client_secret = \"$DEFENDER_CLIENT_SECRET\"\n"
        )
    }

    /// An `ok` dry run whose document is *result*, with nothing warned yet.
    fn planned(result: Json) -> DryRun {
        DryRun {
            outcome: crate::envelope::Outcome {
                command: super::super::deploy::COMMAND.to_owned(),
                status: super::super::result::Status::Passed,
                message: String::new(),
                data: Object::new(),
                exit_code: super::super::result::ExitCode::Success,
                summary: Object::new(),
                next_actions: Vec::new(),
                failure: None,
            },
            warnings: Vec::new(),
            outcome_line: None,
            plan_kind: true,
            result,
            diagnostics: Vec::new(),
            compiled: Vec::new(),
            refused: false,
            policy_names: std::collections::BTreeMap::default(),
        }
    }

    /// The document of a plan that writes the rule [`UUID`] on *tenant*.
    fn one_write(tenant: &str) -> Json {
        json(&format!(
            r#"{{"changes":[{{"action":"upsert","platform":"microsoft_defender","tenant":"{tenant}","uuid":"{UUID}"}}],
                "payloads":{{"microsoft_defender":[
                    {{"uuid":"{UUID}","bodies":{{"{tenant}":[{{"method":"PATCH","url":"u","body":{{"status":"enabled"}}}}]}}}}
                ]}}}}"#
        ))
    }

    /// Runs [`with_stored`] on *dry* with the environment *env* and `--proxy`.
    fn stored_through(
        proxy: Option<&str>,
        dry: &mut DryRun,
        env: Vec<(String, String)>,
        owned: &opentide_compile::Owned,
    ) {
        let env = crate::env::Env::from_pairs(env);
        let cx = Context {
            repo: None,
            env: &env,
            cwd: std::path::Path::new("/ws"),
            debug: false,
            proxy,
            now: jiff::Timestamp::UNIX_EPOCH,
        };
        with_stored(dry, &cx, owned);
    }

    /// [`stored_through`] with no `--proxy`.
    fn stored(dry: &mut DryRun, env: Vec<(String, String)>, owned: &opentide_compile::Owned) {
        stored_through(None, dry, env, owned);
    }

    fn secret() -> (String, String) {
        (
            "DEFENDER_CLIENT_SECRET".to_owned(),
            "golden-stand-in-credential".to_owned(),
        )
    }

    /// A tenant the plan writes nothing to is not signed in to; one whose
    /// `setup` names nothing to sign in with is warned about, by name.
    #[test]
    fn a_tenant_with_no_setup_warns_only_when_the_plan_writes_to_it() {
        let owned = owned_with("[[tenants]]\nname = \"idle\"\n\n[[tenants]]\nname = \"bare\"\n");
        let mut dry = planned(one_write("bare"));
        stored(&mut dry, Vec::new(), &owned);
        let [warning] = dry.warnings.as_slice() else {
            panic!("{:?}", dry.warnings);
        };
        assert!(
            warning.starts_with(
                "microsoft_defender_rule_unread: could not sign in to Microsoft Defender tenant \
                 'bare' to read its rules: "
            ),
            "{warning}"
        );
        assert!(warning.contains("tenant_id"), "{warning}");
        assert!(!dry.outcome.data.contains_key("changes"), "{dry:?}");
    }

    /// A connection that cannot be set up (here: a `--proxy` that is no URL)
    /// is a warning for the tenant, with the reason.
    #[test]
    fn a_connection_that_cannot_be_set_up_is_a_warning() {
        let owned = owned_with(&signed_tenant("lab"));
        let mut dry = planned(one_write("lab"));
        stored_through(Some("http://[no-url"), &mut dry, vec![secret()], &owned);
        let [warning] = dry.warnings.as_slice() else {
            panic!("{:?}", dry.warnings);
        };
        assert!(
            warning.starts_with(
                "microsoft_defender_rule_unread: could not sign in to Microsoft Defender tenant \
                 'lab' to read its rules: "
            ),
            "{warning}"
        );
        assert!(warning.contains("proxy"), "{warning}");
        assert!(!dry.outcome.data.contains_key("changes"), "{dry:?}");
    }

    /// A dry run that planned nothing has no rows to read on any tenant.
    #[test]
    fn a_plan_without_changes_reads_nothing() {
        let owned = owned_with("[[tenants]]\nname = \"bare\"\n");
        let mut dry = planned(json(r#"{"status":"skipped"}"#));
        stored(&mut dry, Vec::new(), &owned);
        assert_eq!(dry.warnings, Vec::<String>::new());
        assert_eq!(dry.result, json(r#"{"status":"skipped"}"#));
    }

    /// A run a host starts inside its own runtime cannot wait for the read:
    /// the tenant is warned about and the plan stands.
    #[test]
    fn a_read_the_runtime_refuses_is_a_warning() {
        let owned = owned_with(&signed_tenant("lab"));
        let mut dry = planned(one_write("lab"));
        let refused = opentide_connectors::runtime::block_on(async {
            stored(&mut dry, vec![secret()], &owned);
            opentide_connectors::runtime::block_on(async {}).unwrap_err()
        })
        .unwrap();
        assert_eq!(dry.warnings, [unread_tenant("lab", &refused.to_string())]);
        assert!(!dry.outcome.data.contains_key("changes"), "{dry:?}");
    }

    /// A sign-in the tenant refuses is one warning for the tenant: no rule
    /// is asked for, and the plan's document is left as it was.
    #[test]
    fn a_refused_sign_in_reads_no_rule_and_changes_no_row() {
        let recorded = recorded();
        let mut token = recorded.interactions[0].clone();
        token.response.status = 401;
        token.response.body = opentide_cassette::cassette::Body::Text(
            r#"{"error":"invalid_client","error_description":"assumed refusal"}"#.to_owned(),
        );
        let cassette = opentide_cassette::Cassette::new(
            &recorded.scenario,
            recorded.recorded_from.clone(),
            vec![token],
        );
        let proxy = opentide_cassette::Proxy::start(
            opentide_cassette::Mode::Replay { cassette },
            opentide_cassette::Redaction::default(),
        )
        .unwrap();
        let mut ca = tempfile::NamedTempFile::new().unwrap();
        std::io::Write::write_all(&mut ca, proxy.ca_pem().as_bytes()).unwrap();
        let mut env: Vec<(String, String)> = proxy
            .client_env(ca.path().to_str().unwrap())
            .into_iter()
            .collect();
        env.push(secret());
        let owned = owned_with(&signed_tenant("lab"));
        let mut dry = planned(one_write("lab"));
        stored(&mut dry, env, &owned);
        let [warning] = dry.warnings.as_slice() else {
            panic!("{:?}", dry.warnings);
        };
        assert!(
            warning.starts_with(
                "microsoft_defender_rule_unread: could not sign in to Microsoft Defender tenant \
                 'lab' to read its rules: "
            ),
            "{warning}"
        );
        let methods: Vec<String> = proxy.requests().into_iter().map(|r| r.method).collect();
        assert_eq!(methods, ["POST"], "the sign-in alone");
        assert!(!dry.outcome.data.contains_key("changes"), "{dry:?}");
        assert_eq!(dry.result, one_write("lab"));
    }

    /// Each outcome is named as the spec's table names it, and `changed`
    /// only when a write would replace something.
    #[test]
    fn each_outcome_is_named() {
        let row = &changes()[0];
        let disable = &changes()[4];
        let outcome = |row: &Json, sent: Sent, changed: &[&str]| {
            let deployed = Deployed {
                sent,
                changed: changed.iter().map(|path| (*path).to_owned()).collect(),
            };
            let read = with_outcome(row, &deployed);
            (
                read.get("outcome")
                    .and_then(Json::as_str)
                    .map(str::to_owned),
                read.get("changed").map(Json::to_compact),
            )
        };
        let named = |text: &str| Some(text.to_owned());
        assert_eq!(outcome(row, Sent::Created, &[]), (named("create"), None));
        assert_eq!(
            outcome(row, Sent::Updated, &["schedule.frequency", "status"]),
            (named("update"), named(r#"["schedule.frequency","status"]"#))
        );
        assert_eq!(
            outcome(row, Sent::Unchanged, &[]),
            (named("unchanged"), None)
        );
        assert_eq!(
            outcome(disable, Sent::Updated, &["status"]),
            (named("disable"), named(r#"["status"]"#))
        );
        assert_eq!(outcome(disable, Sent::Absent, &[]), (named("absent"), None));
        assert_eq!(outcome(row, Sent::Deleted, &[]), (None, None));
        assert_eq!(
            with_outcome(
                &Json::Null,
                &Deployed {
                    sent: Sent::Created,
                    changed: Vec::new(),
                }
            ),
            Json::Null
        );
    }

    #[test]
    fn a_failed_read_says_the_plan_stands() {
        assert_eq!(
            unread("Graph refused to read detection rule x on tenant lab: HTTP 403 (no)"),
            "microsoft_defender_rule_unread: Graph refused to read detection rule x on tenant \
             lab: HTTP 403 (no); the plan shows the write without what it would change"
        );
        assert_eq!(
            unread_tenant("lab", "refused"),
            "microsoft_defender_rule_unread: could not sign in to Microsoft Defender tenant \
             'lab' to read its rules: refused; the plan shows the writes without what they \
             would change"
        );
    }
}
