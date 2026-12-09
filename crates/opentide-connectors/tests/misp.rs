//! MISP's REST client against the cassettes opentide 0.23.0's `share push` and
//! `share retract` recorded on the stand-in of `tests/cassettes/misp/`
//! (UC-4.4b, #834): the calls the engine makes, in its order, each request
//! opentide 0.23.0's (PyMISP's), bodies included (as the same JSON data).

#![expect(clippy::unwrap_used, reason = "a test: a failed set-up is a failure")]

mod cassette_support;

use cassette_support::{replay, repo};
use opentide_compile::json::Json;
use opentide_connectors::misp::{GALAXY_ACTOR, GALAXY_ATTACK, Kind, Misp, MispClient};

const KEY: (&str, &str) = ("MISP_API_KEY", "misp-test-key-only");

/// The bodies opentide 0.23.0 sent, in order, by path.
fn bodies(name: &str, path: &str) -> Vec<Json> {
    let text =
        std::fs::read_to_string(repo().join(format!("tests/cassettes/{name}.json"))).unwrap();
    let cassette: serde_json::Value = serde_json::from_str(&text).unwrap();
    cassette["interactions"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|interaction| {
            interaction["request"]["url"]
                .as_str()
                .unwrap()
                .ends_with(path)
        })
        .map(|interaction| {
            serde_json::from_str(interaction["request"]["body"].as_str().unwrap()).unwrap()
        })
        .collect()
}

fn client(env: &opentide_connectors::Environment, url: &str) -> MispClient {
    MispClient::new("misp-prod", url, KEY.1, true, env, None, "0.0.0").unwrap()
}

#[test]
fn a_push_sends_what_pymisp_sent() {
    let replay = replay("golden/share-push", &[KEY]);
    let prod = client(&replay.env, "https://misp.invalid");
    assert_eq!(prod.get_version().unwrap(), "2.5.17");
    assert_eq!(
        prod.current_organisation_uuid().unwrap(),
        "11111111-1111-4111-8111-111111111111"
    );
    let template = prod.object_template().unwrap();
    assert!(template.found);
    assert_eq!(template.version, Some(5));
    let locked = client(&replay.env, "https://misp.invalid/locked/");
    let refused = locked.get_version().unwrap_err();
    assert_eq!(refused.kind, Kind::Authentication);
    assert_eq!(refused.status, Some(403));

    let attack = prod.galaxy_clusters(GALAXY_ATTACK).unwrap();
    assert_eq!(attack[0].external_ids, ["T1059"]);
    let actors = prod.galaxy_clusters(GALAXY_ACTOR).unwrap();
    assert_eq!(actors[0].ref_tails, ["G0006"]);
    // Read once per client.
    assert_eq!(prod.galaxy_clusters(GALAXY_ATTACK).unwrap(), attack);

    let adds = bodies("golden/share-push", "/events/add");
    let found = prod
        .search_opentide_events("00000000-0000-4000-8048-000000000001")
        .unwrap();
    assert_eq!(found.len(), 1, "another organisation's event");
    let created = prod.add_event(&adds[0]).unwrap();
    assert_eq!(created.event_id, Some(100));
    prod.publish_event(&created.address()).unwrap();
    assert!(
        prod.search_opentide_events("00000000-0000-4000-8048-000000000011")
            .unwrap()
            .is_empty()
    );
    let created = prod.add_event(&adds[1]).unwrap();
    prod.publish_event(&created.address()).unwrap();
    let found = prod
        .search_opentide_events("00000000-0000-4000-8048-000000000012")
        .unwrap();
    assert_eq!(found[0].objects.len(), 2);
    let edits = bodies("golden/share-push", "/events/edit/7");
    let edited = prod.edit_event("7", &edits[0]).unwrap();
    assert_eq!(edited.event_uuid, "e0000000-0000-4000-8048-000000000012");
    prod.publish_event("7").unwrap();
    let unchanged = prod
        .search_opentide_events("00000000-0000-4000-8048-000000000013")
        .unwrap();
    assert!(unchanged[0].published);
    assert_eq!(replay.proxy.verify(), Vec::new());
}

#[test]
fn a_retract_sends_what_pymisp_sent() {
    let replay = replay("golden/share-retract", &[KEY]);
    let prod = client(&replay.env, "https://misp.invalid/");
    prod.get_version().unwrap();
    prod.current_organisation_uuid().unwrap();
    prod.object_template().unwrap();
    let found = prod
        .search_opentide_events("00000000-0000-4000-8048-000000000012")
        .unwrap();
    assert!(found[0].published);
    prod.unpublish_event(&found[0].address()).unwrap();
    assert!(
        prod.search_opentide_events("00000000-0000-4000-8048-000000000020")
            .unwrap()
            .is_empty()
    );
    assert_eq!(replay.proxy.verify(), Vec::new());
}

#[test]
fn an_unreachable_instance_is_a_connectivity_failure() {
    let env = opentide_connectors::Environment::from_pairs([("NO_PROXY", "*")]);
    // A port held but never listening: a connect is refused, and no other
    // test can take the port while this one runs (a dropped listener frees
    // it for whichever test binds next).
    let closed = tokio::net::TcpSocket::new_v4().unwrap();
    closed.bind("127.0.0.1:0".parse().unwrap()).unwrap();
    let port = closed.local_addr().unwrap().port();
    let client = MispClient::new(
        "gone",
        &format!("http://127.0.0.1:{port}"),
        "key",
        false,
        &env,
        None,
        "0.0.0",
    )
    .unwrap();
    let failed = client.get_version().unwrap_err();
    assert_eq!(failed.kind, Kind::Connectivity);
    assert_eq!(failed.reason, "connectivity_failed");
    // #1142: why the call failed is kept, not swallowed; never in the reason.
    let detail = failed.detail.as_deref().unwrap_or_default();
    assert!(
        detail.starts_with(&format!(
            "Cannot reach misp tenant 'gone' at http://127.0.0.1:{port}"
        )),
        "{detail}"
    );
    assert_eq!(failed.to_string(), "connectivity_failed");
    assert!(client.delete_event("1").is_err());
}

/// A galaxy's clusters, answered by *page*: `pages(page)` names the clusters
/// of that page, by number.
struct Clusters(fn(i64) -> std::ops::Range<usize>);

impl wiremock::Respond for Clusters {
    fn respond(&self, request: &wiremock::Request) -> wiremock::ResponseTemplate {
        let body: serde_json::Value = serde_json::from_slice(&request.body).unwrap();
        let page = body["page"].as_i64().unwrap();
        let clusters: Vec<serde_json::Value> = (self.0)(page)
            .map(|number| {
                serde_json::json!({
                    "GalaxyCluster": {
                        "uuid": format!("00000000-0000-4000-8000-{number:012}"),
                        "value": format!("Technique {number}"),
                        "meta": {"external_id": [format!("T{number}")]},
                    },
                    "Galaxy": {"type": GALAXY_ATTACK},
                })
            })
            .collect();
        wiremock::ResponseTemplate::new(200).set_body_json(clusters)
    }
}

/// Loads the ATT&CK galaxy from a server that answers each page with
/// *pages*; the clusters loaded and the number of pages asked for.
fn load_from(pages: fn(i64) -> std::ops::Range<usize>) -> (Vec<String>, usize) {
    let runtime = tokio::runtime::Runtime::new().unwrap();
    let server = runtime.block_on(wiremock::MockServer::start());
    runtime.block_on(
        wiremock::Mock::given(wiremock::matchers::path("/galaxy_clusters/restSearch"))
            .respond_with(Clusters(pages))
            .mount(&server),
    );
    let env = opentide_connectors::Environment::from_pairs([("NO_PROXY", "*")]);
    let client = MispClient::new("misp", &server.uri(), "key", false, &env, None, "0.0.0").unwrap();
    let uuids = client
        .galaxy_clusters(GALAXY_ATTACK)
        .unwrap()
        .into_iter()
        .map(|cluster| cluster.uuid)
        .collect();
    let asked = runtime.block_on(server.received_requests()).unwrap().len();
    (uuids, asked)
}

#[test]
fn a_server_that_ignores_the_page_holds_each_cluster_once() {
    // #2598: every page is the first; the repeat ends the read before it is
    // kept, so no technique is held twice (two make its tag ambiguous).
    let (uuids, asked) = load_from(|_| 0..100);
    assert_eq!(uuids.len(), 100);
    assert_eq!(asked, 2);
}

#[test]
fn pages_that_overlap_keep_each_cluster_once() {
    // #2598: a page that repeats part of the one before adds only what is new.
    let (uuids, asked) = load_from(|page| match page {
        1 => 0..100,
        2 => 50..150,
        _ => 150..160,
    });
    let unique: std::collections::BTreeSet<&String> = uuids.iter().collect();
    assert_eq!(uuids.len(), 160);
    assert_eq!(unique.len(), 160);
    assert_eq!(asked, 3);
}

/// The paths a MISP stand-in was asked for, after `calls` ran on a client of
/// it: each answers `{"Event": {"uuid": "a/b?c#d"}}`, a search a list of one.
fn paths_asked(calls: impl FnOnce(&MispClient)) -> Vec<(String, String, Option<String>)> {
    let runtime = tokio::runtime::Runtime::new().unwrap();
    let server = runtime.block_on(wiremock::MockServer::start());
    let event = serde_json::json!({"Event": {"uuid": "a/b?c#d"}});
    runtime.block_on(async {
        wiremock::Mock::given(wiremock::matchers::path("/events/restSearch"))
            .respond_with(wiremock::ResponseTemplate::new(200).set_body_json([&event]))
            .mount(&server)
            .await;
        wiremock::Mock::given(wiremock::matchers::any())
            .respond_with(wiremock::ResponseTemplate::new(200).set_body_json(&event))
            .mount(&server)
            .await;
    });
    let env = opentide_connectors::Environment::from_pairs([("NO_PROXY", "*")]);
    let client = MispClient::new("misp", &server.uri(), "key", false, &env, None, "0.0.0").unwrap();
    calls(&client);
    runtime
        .block_on(server.received_requests())
        .unwrap()
        .into_iter()
        .map(|request| {
            (
                request.method.to_string(),
                request.url.path().to_owned(),
                request.url.query().map(str::to_owned),
            )
        })
        .collect()
}

#[test]
fn an_event_address_is_one_segment_of_the_path_it_is_asked_for_by() {
    // #2662: the address was written into the path as it was, so an event
    // of uuid `a/b?c#d` asked for `events/edit/a/b`, with a query.
    let asked = paths_asked(|client| {
        assert_eq!(client.search_opentide_events("x").unwrap().len(), 1);
        client
            .edit_event(
                "a/b?c#d",
                &Json::Object(opentide_compile::json::Object::default()),
            )
            .unwrap();
        client.publish_event("a/b?c#d").unwrap();
        client.unpublish_event("a/b?c#d").unwrap();
        client.delete_event("a/b?c#d").unwrap();
    });
    let owned = |method: &str, path: &str| (method.to_owned(), path.to_owned(), None);
    assert_eq!(
        asked[1..],
        [
            owned("GET", "/events/view/a%2Fb%3Fc%23d"),
            owned("POST", "/events/edit/a%2Fb%3Fc%23d"),
            owned("POST", "/events/publish/a%2Fb%3Fc%23d"),
            owned("POST", "/events/unpublish/a%2Fb%3Fc%23d"),
            owned("DELETE", "/events/a%2Fb%3Fc%23d"),
        ]
    );
}
