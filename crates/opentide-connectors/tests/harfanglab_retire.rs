//! HarfangLab's staging delete (#4423, harfanglab-1.0 1.25, "Pull-request staging"):
//! `retire_staged` reads the copy a closed pull request left by its recorded id, checks it is
//! the one, and deletes it. Every request a stand-in tenant receives is compared. Every answer
//! is **synthetic**: the read's and the list's members are not verified on a tenant.

#![expect(clippy::unwrap_used, reason = "a test: a failed set-up is a failure")]

use std::sync::{Arc, Mutex};

use opentide_connectors::Platform as _;
use opentide_connectors::connector::{
    DeployError, DeployScope, Deployer, Retired, StagedDelete, TenantContext,
};
use opentide_connectors::credentials::Mode;
use opentide_connectors::harfanglab::{self, HarfangLab};
use opentide_connectors::runtime::block_on;
use opentide_connectors::{Environment, HttpClient, Tenant};
use serde_json::{Value, json};
use tokio_util::sync::CancellationToken;
use wiremock::{Mock, MockServer, Request, Respond, ResponseTemplate};

const UUID: &str = "00000000-0000-4000-8003-000000000061";
const OTHER: &str = "00000000-0000-4000-8003-000000000062";
/// A YARA file's id, as the tenant gave it.
const FILE: &str = "17";

const SOURCES: &str = "sigma_source_id = \"sigma-src\"\nyara_source_id = \"yara-src\"\n";
const BASE: &str = "/api/data/threat_intelligence";
const NOT_FOUND: &str = r#"{"detail": "Not found."}"#;

const GET_SIGMA: &str =
    "GET /api/data/threat_intelligence/SigmaRule/00000000-0000-4000-8003-000000000061/";
const DELETE_SIGMA: &str =
    "DELETE /api/data/threat_intelligence/SigmaRule/00000000-0000-4000-8003-000000000061/";
const GET_UUID_FILE: &str =
    "GET /api/data/threat_intelligence/YaraFile/00000000-0000-4000-8003-000000000061/";
const GET_FILE: &str = "GET /api/data/threat_intelligence/YaraFile/17/";
const DELETE_FILE: &str = "DELETE /api/data/threat_intelligence/YaraFile/17/";
const LIST: &str = "GET /api/data/threat_intelligence/YaraFile/";

type Answer = Box<dyn Fn(&str) -> (u16, String) + Send + Sync>;

struct Fake {
    answer: Answer,
    seen: Arc<Mutex<Vec<String>>>,
}

impl Respond for Fake {
    fn respond(&self, request: &Request) -> ResponseTemplate {
        let line = format!("{} {}", request.method, request.url.path());
        let (status, body) = (self.answer)(&line);
        self.seen.lock().unwrap().push(line);
        ResponseTemplate::new(status).set_body_string(body)
    }
}

/// A stand-in tenant of the setup *sources*, answering by the request line.
struct Stand {
    _runtime: tokio::runtime::Runtime,
    _server: MockServer,
    tenant: Tenant,
    http: HttpClient,
    seen: Arc<Mutex<Vec<String>>>,
}

impl Stand {
    fn new(answer: impl Fn(&str) -> (u16, String) + Send + Sync + 'static) -> Self {
        Self::of(SOURCES, answer)
    }

    fn of(sources: &str, answer: impl Fn(&str) -> (u16, String) + Send + Sync + 'static) -> Self {
        let runtime = tokio::runtime::Runtime::new().unwrap();
        let server = runtime.block_on(MockServer::start());
        let seen = Arc::default();
        runtime.block_on(
            Mock::given(wiremock::matchers::any())
                .respond_with(Fake {
                    answer: Box::new(answer),
                    seen: Arc::clone(&seen),
                })
                .mount(&server),
        );
        let setup: opentide_core::json::Object = toml::from_str(&format!(
            "url = \"{}/\"\napi_token = \"$HARFANGLAB_API_TOKEN\"\n{sources}",
            server.uri()
        ))
        .unwrap();
        let env =
            Environment::from_pairs([("NO_PROXY", "*"), ("HARFANGLAB_API_TOKEN", "test-only")]);
        let tenant = Tenant::from_setup(
            "harfanglab",
            "hl",
            &setup,
            &env,
            Mode::Required,
            &harfanglab::http_defaults(),
        )
        .unwrap();
        let http = HttpClient::new(&tenant.label, &tenant.http, &env, None).unwrap();
        Self {
            _runtime: runtime,
            _server: server,
            tenant,
            http,
            seen,
        }
    }

    fn retire(&self, request: &StagedDelete) -> Result<Retired, DeployError> {
        let cancel = CancellationToken::new();
        let cx = TenantContext {
            tenant: &self.tenant,
            http: &self.http,
            cancel: &cancel,
        };
        block_on(async { HarfangLab::default().retire_staged(cx, request).await }).unwrap()
    }

    fn seen(&self) -> Vec<String> {
        std::mem::take(&mut self.seen.lock().unwrap())
    }
}

fn yara(uuid: &str) -> String {
    format!("rule r {{ meta: id = \"{uuid}\" condition: true }}")
}

fn file_with(id: &Value, source: &Value, content: &str) -> String {
    json!({"id": id, "source_id": source, "content": content}).to_string()
}

/// The YARA file [`FILE`] of the tenant's source, with [`UUID`]'s marker.
fn marked() -> String {
    file_with(&json!(FILE), &json!("yara-src"), &yara(UUID))
}

fn sigma_rule(source: &str) -> String {
    json!({"id": UUID, "source_id": source}).to_string()
}

fn binding() -> StagedDelete {
    StagedDelete::new(FILE, UUID)
}

fn sigma_binding() -> StagedDelete {
    StagedDelete::new(UUID, UUID)
}

/// A tenant answering the read of one address with *body* and every `DELETE` with `204`.
fn holding(read: &'static str, body: String) -> Stand {
    Stand::new(move |line| {
        if line == read {
            (200, body.clone())
        } else if line.starts_with("DELETE ") {
            (204, String::new())
        } else {
            (404, NOT_FOUND.to_owned())
        }
    })
}

#[test]
fn harfanglab_makes_the_ownership_check() {
    assert!(HarfangLab::default().deployer().unwrap().retires_staged());
}

#[test]
fn a_sigma_rule_of_the_tenants_source_is_deleted() {
    let stand = holding(GET_SIGMA, sigma_rule("sigma-src"));
    assert_eq!(stand.retire(&sigma_binding()).unwrap(), Retired::Deleted);
    assert_eq!(stand.seen(), [GET_SIGMA, DELETE_SIGMA]);
}

#[test]
fn the_deprecated_source_id_stands_for_both_kinds() {
    for (read, delete, body, request) in [
        (GET_SIGMA, DELETE_SIGMA, sigma_rule("both"), sigma_binding()),
        (
            GET_FILE,
            DELETE_FILE,
            file_with(&json!(FILE), &json!("both"), &yara(UUID)),
            binding(),
        ),
    ] {
        let stand = Stand::of("source_id = \"both\"\n", move |line| {
            if line == read {
                (200, body.clone())
            } else {
                (204, String::new())
            }
        });
        assert_eq!(stand.retire(&request).unwrap(), Retired::Deleted);
        assert_eq!(stand.seen(), [read, delete]);
    }
}

#[test]
fn a_rule_of_another_source_or_none_is_left() {
    for (body, found) in [
        (sigma_rule("yara-src"), "source yara-src"),
        (
            json!({"id": UUID, "source_id": null}).to_string(),
            "no source",
        ),
    ] {
        let stand = holding(GET_SIGMA, body);
        assert_eq!(
            stand.retire(&sigma_binding()).unwrap(),
            Retired::Left(format!(
                "HarfangLab Sigma rule {UUID} is in {found}, not the tenant's \
                 `sigma_source_id` sigma-src"
            ))
        );
        assert_eq!(stand.seen(), [GET_SIGMA]);
    }
    let stand = holding(
        GET_FILE,
        file_with(&json!(FILE), &json!("sigma-src"), &yara(UUID)),
    );
    assert_eq!(
        stand.retire(&binding()).unwrap(),
        Retired::Left(
            "HarfangLab YARA file 17 is in source sigma-src, not the tenant's `yara_source_id` \
             yara-src"
                .to_owned()
        )
    );
    assert_eq!(stand.seen(), [GET_FILE]);
}

#[test]
fn a_tenant_with_no_source_of_the_kind_keeps_what_it_reads() {
    for (sources, read, body, request, noun, key) in [
        (
            "yara_source_id = \"yara-src\"\n",
            GET_SIGMA,
            sigma_rule("yara-src"),
            sigma_binding(),
            format!("Sigma rule {UUID}"),
            "sigma_source_id",
        ),
        (
            "sigma_source_id = \"sigma-src\"\n",
            GET_FILE,
            marked(),
            binding(),
            "YARA file 17".to_owned(),
            "yara_source_id",
        ),
    ] {
        let stand = Stand::of(sources, move |_| (200, body.clone()));
        let error = stand.retire(&request).unwrap_err();
        assert_eq!(error.scope, DeployScope::Rule);
        assert_eq!(error.failure.code, "harfanglab_rule_lookup_failed");
        assert_eq!(error.failure.status, Some(200));
        assert!(
            error.failure.message.starts_with(&format!(
                "HarfangLab {noun} is not known to be in the tenant's source: neither `{key}` \
                 nor `source_id` is set, so nothing was deleted. Set `{key}`"
            )),
            "{}",
            error.failure.message
        );
        assert_eq!(stand.seen(), [read]);
    }
}

#[test]
fn a_sigma_rule_not_found_is_gone() {
    let stand = unfound(SOURCES, 200, page_of(&[("18", "yara-src", OTHER)]));
    assert_eq!(stand.retire(&sigma_binding()).unwrap(), Retired::Gone);
    // Read at both addresses its value can name, then the list; nothing deleted.
    assert_eq!(stand.seen(), [GET_SIGMA, GET_UUID_FILE, LIST]);
}

/// A tenant with no YARA source has none to hold the rule's file: the two `404`s are enough.
#[test]
fn a_sigma_rule_not_found_on_a_tenant_with_no_yara_source_is_gone_unlisted() {
    let stand = unfound("sigma_source_id = \"sigma-src\"\n", 500, String::new());
    assert_eq!(stand.retire(&sigma_binding()).unwrap(), Retired::Gone);
    assert_eq!(stand.seen(), [GET_SIGMA, GET_UUID_FILE]);
}

/// A YARA file's id can differ from the rule's UUID: one that carries the rule's marker in the
/// YARA source keeps the entry, and is named (harfanglab-1.0 1.25).
#[test]
fn a_uuid_value_not_found_with_a_marked_file_is_a_failure() {
    let stand = unfound(
        SOURCES,
        200,
        page_of(&[
            ("17", "yara-src", UUID),
            ("18", "yara-src", OTHER),
            ("19", "yara-src", UUID),
        ]),
    );
    let error = stand.retire(&sigma_binding()).unwrap_err();
    assert_eq!(error.scope, DeployScope::Rule);
    assert_eq!(error.failure.code, "harfanglab_rule_lookup_failed");
    assert_eq!(error.failure.status, Some(404));
    assert_eq!(
        error.failure.message,
        format!(
            "the Sigma rule and the YARA file {UUID} answered 404, but the tenant's YARA \
             source holds a file with the rule's marker, meta id = \"{UUID}\": 17, 19. The \
             recorded value is not its id, so nothing proves which copy it is; rule \
             \"{UUID}\" of tenant \"hl\" is left for the next run"
        )
    );
    assert_eq!(stand.seen(), [GET_SIGMA, GET_UUID_FILE, LIST]);
}

/// A marked file that deployment state names by its own id is not what the UUID stands for: the
/// Sigma rule it stands for is gone (#4851). Any other marked file still keeps the entry.
#[test]
fn a_uuid_value_not_found_beside_a_file_the_state_names_is_gone() {
    let request = sigma_binding().named_files(vec!["17".to_owned()]);
    let stand = unfound(SOURCES, 200, page_of(&[("17", "yara-src", UUID)]));
    assert_eq!(stand.retire(&request).unwrap(), Retired::Gone);
    assert_eq!(stand.seen(), [GET_SIGMA, GET_UUID_FILE, LIST]);
    let both = [("17", "yara-src", UUID), ("19", "yara-src", UUID)];
    let stand = unfound(SOURCES, 200, page_of(&both));
    let error = stand.retire(&request).unwrap_err();
    let message = &error.failure.message;
    assert!(message.contains(": 19."), "{message}");
    assert!(!message.contains("17"), "{message}");
}

/// When the default branch deploys the rule to the tenant as a YARA file, a marked file of the
/// YARA source is production's: it is left and the entry forgotten, nothing deleted
/// (harfanglab-1.0 1.27). An unread listing still keeps the entry.
#[test]
fn a_uuid_value_not_found_with_productions_marked_file_is_left() {
    let stand = unfound(SOURCES, 200, page_of(&[("17", "yara-src", UUID)]));
    let request = sigma_binding().production_yara(true);
    assert_eq!(
        stand.retire(&request).unwrap(),
        Retired::Left(format!(
            "the Sigma rule and the YARA file {UUID} answered 404, and the tenant's YARA source \
             holds 17, which carries the rule's marker: the default branch deploys the rule \
             there as a YARA file, so it is production's"
        ))
    );
    assert_eq!(stand.seen(), [GET_SIGMA, GET_UUID_FILE, LIST]);

    let stand = unfound(SOURCES, 200, page_of(&[("18", "yara-src", OTHER)]));
    assert_eq!(stand.retire(&request).unwrap(), Retired::Gone);
    assert_eq!(stand.seen(), [GET_SIGMA, GET_UUID_FILE, LIST]);

    let stand = unfound(SOURCES, 500, String::new());
    let error = stand.retire(&request).unwrap_err();
    assert_eq!(error.failure.code, "harfanglab_rule_lookup_failed");
    assert_eq!(error.scope, DeployScope::Rule);
}

/// More than one marked file in the YARA source proves none of them production's: the entry is
/// kept, even where the tip deploys the rule there as a YARA file (harfanglab-1.0 1.28).
#[test]
fn a_uuid_value_not_found_with_several_marked_files_is_a_failure() {
    let stand = unfound(
        SOURCES,
        200,
        page_of(&[("17", "yara-src", UUID), ("19", "yara-src", UUID)]),
    );
    let error = stand
        .retire(&sigma_binding().production_yara(true))
        .unwrap_err();
    assert_eq!(error.scope, DeployScope::Rule);
    assert_eq!(error.failure.code, "harfanglab_rule_lookup_failed");
    assert!(
        error.failure.message.contains(": 17, 19."),
        "{}",
        error.failure.message
    );
    assert_eq!(stand.seen(), [GET_SIGMA, GET_UUID_FILE, LIST]);
}

/// Only the YARA source counts: a marked file of another source, or none, is not the rule's.
#[test]
fn a_uuid_value_not_found_with_a_marked_file_elsewhere_is_gone() {
    let files = json!([
        {"id": "17", "source_id": "sigma-src", "content": yara(UUID)},
        {"id": "18", "source_id": null, "content": yara(UUID)},
    ]);
    let body = json!({"count": 2, "next": null, "results": files}).to_string();
    let stand = unfound(SOURCES, 200, body);
    assert_eq!(stand.retire(&sigma_binding()).unwrap(), Retired::Gone);
    assert_eq!(stand.seen(), [GET_SIGMA, GET_UUID_FILE, LIST]);
}

#[test]
fn a_uuid_value_not_found_with_an_unread_listing_is_a_failure() {
    for (status, body) in [
        (
            200,
            json!({"count": 2, "next": null, "results": []}).to_string(),
        ),
        (200, "{}".to_owned()),
        (403, String::new()),
        (500, String::new()),
    ] {
        let stand = unfound(SOURCES, status, body.clone());
        let error = stand.retire(&sigma_binding()).unwrap_err();
        assert_eq!(error.scope, DeployScope::Rule, "{status} {body}");
        assert_eq!(error.failure.code, "harfanglab_rule_lookup_failed");
        assert!(
            error.failure.message.starts_with(&format!(
                "the Sigma rule and the YARA file {UUID} answered 404, and the list of YARA \
                 files could not be read completely"
            )),
            "{error}"
        );
        assert_eq!(stand.seen(), [GET_SIGMA, GET_UUID_FILE, LIST], "{body}");
    }
}

/// A record written before YARA ids were stored holds the rule's UUID for a YARA file.
#[test]
fn a_uuid_value_falls_back_from_the_sigma_rule_to_the_yara_file() {
    let body = file_with(&json!(UUID), &json!("yara-src"), &yara(UUID));
    let stand = holding(GET_UUID_FILE, body);
    assert_eq!(stand.retire(&sigma_binding()).unwrap(), Retired::Deleted);
    assert_eq!(
        stand.seen(),
        [
            GET_SIGMA.to_owned(),
            GET_UUID_FILE.to_owned(),
            format!("DELETE {BASE}/YaraFile/{UUID}/"),
        ]
    );
}

/// Where the tip deploys the rule to the tenant as a YARA file, a marked file found at the
/// UUID's own address is production's: left, nothing deleted (harfanglab-1.0 1.28). A displaced
/// value is not asked for the marker, so it is still deleted.
#[test]
fn a_productions_yara_file_at_the_uuid_address_is_left() {
    let body = file_with(&json!(UUID), &json!("yara-src"), &yara(UUID));
    let stand = holding(GET_UUID_FILE, body.clone());
    assert_eq!(
        stand
            .retire(&sigma_binding().production_yara(true))
            .unwrap(),
        Retired::Left(format!(
            "the YARA file {UUID} carries the rule's marker, and the default branch deploys the \
             rule there as a YARA file, so it is production's"
        ))
    );
    assert_eq!(stand.seen(), [GET_SIGMA, GET_UUID_FILE]);

    let stand = holding(GET_UUID_FILE, body);
    let displaced = StagedDelete::displaced(UUID, UUID).production_yara(true);
    assert_eq!(stand.retire(&displaced).unwrap(), Retired::Deleted);
}

#[test]
fn a_route_404_of_the_sigma_read_is_a_failure_and_reads_nothing_else() {
    for body in ["<html>not found</html>", "{}", r#"{"detail": 3}"#] {
        let stand = Stand::new(move |_| (404, body.to_owned()));
        let error = stand.retire(&sigma_binding()).unwrap_err();
        assert_eq!(error.scope, DeployScope::Rule, "{body}");
        assert_eq!(error.failure.code, "tenant_refused");
        assert_eq!(error.failure.status, Some(404));
        assert_eq!(stand.seen(), [GET_SIGMA]);
    }
}

#[test]
fn a_yara_file_with_the_rules_marker_is_deleted() {
    let stand = holding(GET_FILE, marked());
    assert_eq!(stand.retire(&binding()).unwrap(), Retired::Deleted);
    assert_eq!(stand.seen(), [GET_FILE, DELETE_FILE]);
}

/// A number is read as its text, for the file's `id` and its `source_id` alike.
#[test]
fn a_numeric_id_and_source_are_read_as_text() {
    let stand = Stand::of("yara_source_id = \"3\"\n", |line| {
        if line == GET_FILE {
            (200, file_with(&json!(17), &json!(3), &yara(UUID)))
        } else {
            (200, String::new())
        }
    });
    assert_eq!(stand.retire(&binding()).unwrap(), Retired::Deleted);
    assert_eq!(stand.seen(), [GET_FILE, DELETE_FILE]);
}

#[test]
fn a_yara_file_without_the_rules_marker_is_left() {
    for content in [
        "rule r { condition: true }".to_owned(),
        yara(OTHER),
        format!("// meta: id = \"{UUID}\"\nrule r {{ condition: true }}"),
        format!("rule r {{ strings: $a = \"{UUID}\" condition: $a }}"),
        format!("rule r {{ meta: uuid = \"{UUID}\" condition: true }}"),
        yara(&UUID.replace('-', "")),
    ] {
        let stand = holding(
            GET_FILE,
            file_with(&json!(FILE), &json!("yara-src"), &content),
        );
        assert_eq!(
            stand.retire(&binding()).unwrap(),
            Retired::Left(format!(
                "HarfangLab YARA file 17 does not carry the marker of its rule, meta id = \
                 \"{UUID}\""
            )),
            "{content}"
        );
        assert_eq!(stand.seen(), [GET_FILE], "{content}");
    }
}

#[test]
fn a_displaced_yara_file_needs_no_marker_but_the_yara_source() {
    let unmarked = file_with(&json!(FILE), &json!("yara-src"), &yara(OTHER));
    let displaced = StagedDelete::displaced(FILE, UUID);
    let stand = holding(GET_FILE, unmarked);
    assert_eq!(stand.retire(&displaced).unwrap(), Retired::Deleted);
    assert_eq!(stand.seen(), [GET_FILE, DELETE_FILE]);

    let elsewhere = file_with(&json!(FILE), &json!("other-src"), &yara(UUID));
    let stand = holding(GET_FILE, elsewhere);
    assert_eq!(
        stand.retire(&displaced).unwrap(),
        Retired::Left(
            "HarfangLab YARA file 17 is in source other-src, not the tenant's `yara_source_id` \
             yara-src"
                .to_owned()
        )
    );
    assert_eq!(stand.seen(), [GET_FILE]);
}

#[test]
fn a_value_that_is_not_one_path_segment_sends_nothing() {
    for id in ["", " ", "\t", "\u{a0}", ".", ".."] {
        let stand = Stand::new(|_| (200, marked()));
        for request in [
            StagedDelete::new(id, UUID),
            StagedDelete::displaced(id, UUID),
        ] {
            let error = stand.retire(&request).unwrap_err();
            assert_eq!(error.scope, DeployScope::Rule, "{id:?}");
            assert_eq!(error.failure.code, "harfanglab_rule_lookup_failed");
            assert_eq!(error.failure.status, None);
            assert_eq!(
                error.failure.message,
                format!(
                    "the recorded value {id:?} cannot be one segment of a request's path, so \
                     nothing was sent; rule {id:?} of tenant \"hl\" is left for the next run"
                )
            );
        }
        assert_eq!(stand.seen(), Vec::<String>::new(), "{id:?}");
    }
}

/// A YARA file's id holds its name (#4598), so it is sent percent-encoded as one segment, and
/// the file is deleted only when the answer's `id` is the recorded value.
#[test]
fn a_yara_id_that_needs_encoding_is_read_and_deleted_as_one_segment() {
    for (id, segment) in [
        ("yara-src-Loader in memory", "yara-src-Loader%20in%20memory"),
        ("yara-src-100% [x]?", "yara-src-100%25%20[x]%3F"),
        ("yara-src-a%20b", "yara-src-a%2520b"),
        ("yara-src-a/../b", "yara-src-a%2F..%2Fb"),
        ("yara-src-é#1", "yara-src-%C3%A9%231"),
        ("yara-src-end ", "yara-src-end%20"),
    ] {
        let read = format!("GET {BASE}/YaraFile/{segment}/");
        let delete = format!("DELETE {BASE}/YaraFile/{segment}/");
        for (answered, outcome) in [(id, true), ("yara-src-other", false)] {
            let body = file_with(&json!(answered), &json!("yara-src"), &yara(UUID));
            let stand = Stand::new(move |line| {
                if line.starts_with("DELETE ") {
                    (204, String::new())
                } else {
                    (200, body.clone())
                }
            });
            let retired = stand.retire(&StagedDelete::new(id, UUID));
            if outcome {
                assert_eq!(retired.unwrap(), Retired::Deleted, "{id:?}");
                assert_eq!(stand.seen(), [read.clone(), delete.clone()], "{id:?}");
            } else {
                retired.unwrap_err();
                assert_eq!(stand.seen(), std::slice::from_ref(&read), "{id:?}");
            }
        }
    }
}

/// A value is not case-folded: the address is the recorded one.
#[test]
fn a_value_is_sent_as_recorded() {
    let stand = Stand::new(|_| (500, String::new()));
    stand
        .retire(&StagedDelete::new("AbC-_.~17", UUID))
        .unwrap_err();
    assert_eq!(stand.seen(), [format!("GET {BASE}/YaraFile/AbC-_.~17/")]);
}

#[test]
fn a_200_that_is_not_the_file_deletes_nothing() {
    let marker = yara(UUID);
    for (body, why) in [
        (
            file_with(&json!("18"), &json!("yara-src"), &marker),
            "its `id` is not the recorded value",
        ),
        (
            file_with(&json!(" 17"), &json!("yara-src"), &marker),
            "its `id` is not the recorded value",
        ),
        (
            file_with(&json!([17]), &json!("yara-src"), &marker),
            "its `id` is not the recorded value",
        ),
        (
            json!({"source_id": "yara-src", "content": marker}).to_string(),
            "its `id` is not the recorded value",
        ),
        (
            json!({"id": FILE, "source_id": "yara-src"}).to_string(),
            "it has no text `content`",
        ),
        (
            json!({"id": FILE, "source_id": "yara-src", "content": null}).to_string(),
            "it has no text `content`",
        ),
        (
            json!({"id": FILE, "content": marker}).to_string(),
            "it has no `source_id`",
        ),
        (
            file_with(&json!(FILE), &json!({"id": "yara-src"}), &marker),
            "its `source_id` is not text",
        ),
        (
            json!([{"id": FILE}]).to_string(),
            "its `id` is not the recorded value",
        ),
        ("{}".to_owned(), "its `id` is not the recorded value"),
        ("<html></html>".to_owned(), "it is not JSON"),
    ] {
        for request in [binding(), StagedDelete::displaced(FILE, UUID)] {
            let answer = body.clone();
            let stand = Stand::new(move |_| (200, answer.clone()));
            let error = stand.retire(&request).unwrap_err();
            assert_eq!(error.scope, DeployScope::Rule, "{body}");
            assert_eq!(error.failure.code, "harfanglab_rule_lookup_failed");
            assert_eq!(error.failure.status, Some(200));
            assert_eq!(
                error.failure.message,
                format!(
                    "the answer is not the YARA file asked for: {why}; rule \"17\" of tenant \
                     \"hl\" is left for the next run"
                ),
                "{body}"
            );
            assert_eq!(stand.seen(), [GET_FILE], "{body}");
        }
    }
}

#[test]
fn a_200_that_is_not_the_sigma_rule_deletes_nothing() {
    for body in [
        json!({"id": OTHER, "source_id": "sigma-src"}).to_string(),
        json!({"id": UUID}).to_string(),
        "[]".to_owned(),
    ] {
        let answer = body.clone();
        let stand = Stand::new(move |_| (200, answer.clone()));
        let error = stand.retire(&sigma_binding()).unwrap_err();
        assert_eq!(error.scope, DeployScope::Rule, "{body}");
        assert_eq!(error.failure.code, "harfanglab_rule_lookup_failed");
        assert_eq!(stand.seen(), [GET_SIGMA], "{body}");
    }
}

#[test]
fn another_2xx_of_the_read_is_a_failure() {
    let stand = Stand::new(|_| (203, marked()));
    let error = stand.retire(&binding()).unwrap_err();
    assert_eq!(error.failure.code, "tenant_refused");
    assert_eq!(error.failure.status, Some(203));
    assert_eq!(stand.seen(), [GET_FILE]);
}

/// One complete page of files (id, source), each with [`UUID`]'s marker.
fn page(files: &[(&str, &str)]) -> String {
    let marked: Vec<_> = files
        .iter()
        .map(|(id, source)| (*id, *source, UUID))
        .collect();
    page_of(&marked)
}

/// One complete page of files (id, source, marker).
fn page_of(files: &[(&str, &str, &str)]) -> String {
    let results: Vec<Value> = files
        .iter()
        .map(|(id, source, marker)| json!({"id": id, "source_id": source, "content": yara(marker)}))
        .collect();
    json!({"count": results.len(), "next": null, "results": results}).to_string()
}

/// A tenant answering every read `404` and the listing with *status* and *body*.
fn unfound(sources: &str, status: u16, body: String) -> Stand {
    Stand::of(sources, move |line| {
        if line == LIST {
            (status, body.clone())
        } else {
            (404, NOT_FOUND.to_owned())
        }
    })
}

#[test]
fn a_file_not_found_is_gone_only_when_the_complete_listing_lacks_it() {
    let stand = unfound(SOURCES, 200, page(&[("18", "yara-src"), ("170", "other")]));
    assert_eq!(stand.retire(&binding()).unwrap(), Retired::Gone);
    assert_eq!(stand.seen(), [GET_FILE, LIST]);
}

/// The listing holds the id as the tenant writes it, not as the path encodes it (#4598).
#[test]
fn an_encoded_id_not_found_is_gone_only_when_the_complete_listing_lacks_it() {
    let id = "yara-src-Loader in memory";
    let read = format!("GET {BASE}/YaraFile/yara-src-Loader%20in%20memory/");
    let request = StagedDelete::new(id, UUID);

    let stand = unfound(SOURCES, 200, page(&[(id, "yara-src")]));
    let error = stand.retire(&request).unwrap_err();
    assert_eq!(error.failure.code, "harfanglab_rule_lookup_failed");
    assert_eq!(stand.seen(), [read.as_str(), LIST]);

    let stand = unfound(SOURCES, 200, page(&[("yara-src-Loader", "yara-src")]));
    assert_eq!(stand.retire(&request).unwrap(), Retired::Gone);
    assert_eq!(stand.seen(), [read.as_str(), LIST]);
}

#[test]
fn a_file_not_found_but_not_proven_gone_is_a_failure() {
    let listed = |source: &str| {
        format!(
            "YARA file 17 answered 404, but the tenant lists it in source {source}: check \
             `yara_source_id`"
        )
    };
    let incomplete = "YARA file 17 answered 404, and the list of YARA files could not be read \
                      completely, so it is not known to be gone"
        .to_owned();
    for (status, body, why) in [
        (200, page(&[("17", "yara-src")]), listed("yara-src")),
        (200, page(&[("17", "sigma-src")]), listed("sigma-src")),
        (
            200,
            json!({"count": 2, "next": null, "results": []}).to_string(),
            incomplete.clone(),
        ),
        (200, "{}".to_owned(), incomplete.clone()),
        (500, String::new(), incomplete),
    ] {
        let stand = unfound(SOURCES, status, body.clone());
        let error = stand.retire(&binding()).unwrap_err();
        assert_eq!(error.scope, DeployScope::Rule, "{body}");
        assert_eq!(error.failure.code, "harfanglab_rule_lookup_failed");
        assert_eq!(
            error.failure.message,
            format!("{why}; rule \"17\" of tenant \"hl\" is left for the next run"),
            "{body}"
        );
        assert_eq!(stand.seen(), [GET_FILE, LIST], "{body}");
    }
}

#[test]
fn a_file_not_found_on_a_tenant_with_no_yara_source_is_a_failure() {
    let stand = unfound("sigma_source_id = \"sigma-src\"\n", 200, page(&[]));
    let error = stand.retire(&binding()).unwrap_err();
    assert_eq!(error.scope, DeployScope::Rule);
    assert_eq!(error.failure.code, "harfanglab_rule_lookup_failed");
    assert!(
        error
            .failure
            .message
            .contains("nothing proves it gone; rule \"17\""),
        "{error}"
    );
    assert_eq!(stand.seen(), [GET_FILE]);
}

/// A tenant holding [`FILE`] and the Sigma rule, whose `DELETE` answers *status* and *body*,
/// and whose listing is *listing*.
fn refusing(status: u16, body: &'static str, listing: String) -> Stand {
    Stand::new(move |line| {
        if line.starts_with("DELETE ") {
            (status, body.to_owned())
        } else if line == GET_FILE {
            (200, marked())
        } else if line == GET_SIGMA {
            (200, sigma_rule("sigma-src"))
        } else {
            (200, listing.clone())
        }
    })
}

#[test]
fn any_2xx_of_the_delete_is_deleted() {
    for status in [200, 202, 204] {
        let stand = refusing(status, "", page(&[]));
        assert_eq!(stand.retire(&binding()).unwrap(), Retired::Deleted);
        assert_eq!(stand.seen(), [GET_FILE, DELETE_FILE]);
    }
}

#[test]
fn a_delete_that_finds_nothing_is_read_as_the_read_is() {
    let stand = refusing(404, NOT_FOUND, page(&[]));
    assert_eq!(stand.retire(&sigma_binding()).unwrap(), Retired::Gone);
    assert_eq!(stand.seen(), [GET_SIGMA, DELETE_SIGMA]);

    let stand = refusing(404, NOT_FOUND, page(&[("18", "yara-src")]));
    assert_eq!(stand.retire(&binding()).unwrap(), Retired::Gone);
    assert_eq!(stand.seen(), [GET_FILE, DELETE_FILE, LIST]);

    let stand = refusing(404, NOT_FOUND, page(&[("17", "yara-src")]));
    let error = stand.retire(&binding()).unwrap_err();
    assert_eq!(error.failure.code, "harfanglab_rule_lookup_failed");
    assert_eq!(stand.seen(), [GET_FILE, DELETE_FILE, LIST]);
}

#[test]
fn a_refused_delete_is_the_rules_failure() {
    for (status, body) in [(500, ""), (404, "<html></html>"), (400, NOT_FOUND)] {
        let stand = refusing(status, body, page(&[]));
        let error = stand.retire(&binding()).unwrap_err();
        assert_eq!(error.scope, DeployScope::Rule, "{status}");
        assert_eq!(error.failure.code, "tenant_refused");
        assert_eq!(error.failure.status, Some(status));
        assert_eq!(
            error.failure.message,
            format!(
                "Could not delete the staging copy on HarfangLab tenant hl (HTTP {status}); rule \
                 \"17\" of tenant \"hl\" is left for the next run"
            )
        );
        assert_eq!(stand.seen(), [GET_FILE, DELETE_FILE]);
    }
}

#[test]
fn a_refused_credential_stops_the_tenant_at_the_read_and_at_the_delete() {
    // A `401` refuses the credential at either kind; a `403` only at a Sigma rule.
    for (status, request, read, delete) in [
        (401, binding(), GET_FILE, DELETE_FILE),
        (401, sigma_binding(), GET_SIGMA, DELETE_SIGMA),
        (403, sigma_binding(), GET_SIGMA, DELETE_SIGMA),
    ] {
        let stand = Stand::new(move |_| (status, String::new()));
        let error = stand.retire(&request).unwrap_err();
        assert_eq!(error.scope, DeployScope::Tenant, "{status} {read}");
        assert_eq!(error.failure.code, "authentication_failed");
        assert_eq!(error.failure.status, Some(status));
        assert!(!error.failure.message.contains("next run"), "{error}");
        assert_eq!(stand.seen(), [read]);

        let stand = refusing(status, "", page(&[]));
        let error = stand.retire(&request).unwrap_err();
        assert_eq!(error.scope, DeployScope::Tenant, "{status} {delete}");
        assert_eq!(error.failure.code, "authentication_failed");
        assert_eq!(stand.seen(), [read, delete]);
    }
}

/// A `403` at a YARA file is the rule's failure, as the connectivity check reads a token that
/// may not read YARA files (harfanglab-1.0, "Setup checks"): the entry is kept and the tenant's
/// other copies are still deleted. So is a `403` at the `YaraFile/` fallback of a UUID value.
#[test]
fn a_403_at_a_yara_file_is_the_rules_failure() {
    let stand = Stand::new(|_| (403, String::new()));
    let error = stand.retire(&binding()).unwrap_err();
    assert_eq!(error.scope, DeployScope::Rule);
    assert_eq!(error.failure.status, Some(403));
    assert!(error.failure.message.contains("next run"), "{error}");
    assert_eq!(stand.seen(), [GET_FILE]);

    let stand = refusing(403, "", page(&[]));
    let error = stand.retire(&binding()).unwrap_err();
    assert_eq!(error.scope, DeployScope::Rule);
    assert_eq!(error.failure.status, Some(403));
    assert_eq!(stand.seen(), [GET_FILE, DELETE_FILE]);

    let stand = Stand::new(|line| {
        if line == GET_SIGMA {
            (404, NOT_FOUND.to_owned())
        } else {
            (403, String::new())
        }
    });
    let error = stand.retire(&sigma_binding()).unwrap_err();
    assert_eq!(error.scope, DeployScope::Rule);
    assert_eq!(error.failure.status, Some(403));
    assert_eq!(stand.seen(), [GET_SIGMA, GET_UUID_FILE]);
}

#[test]
fn a_tenant_that_does_not_answer_stops_the_tenant() {
    let stand = Stand::of(SOURCES, |_| (200, String::new()));
    // Port 1: nothing listens on it, and no other test's server is ever given it.
    let env = Environment::from_pairs([("NO_PROXY", "*"), ("HARFANGLAB_API_TOKEN", "test-only")]);
    let setup: opentide_core::json::Object = toml::from_str(&format!(
        "url = \"http://127.0.0.1:1\"\napi_token = \"$HARFANGLAB_API_TOKEN\"\n{SOURCES}"
    ))
    .unwrap();
    let tenant = Tenant::from_setup(
        "harfanglab",
        "hl",
        &setup,
        &env,
        Mode::Required,
        &harfanglab::http_defaults(),
    )
    .unwrap();
    let stand = Stand { tenant, ..stand };
    let error = stand.retire(&binding()).unwrap_err();
    assert_eq!(error.scope, DeployScope::Tenant);
    assert_eq!(error.failure.code, "tenant_unreachable");
}
