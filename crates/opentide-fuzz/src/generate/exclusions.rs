//! Exclusions (#5470): the entries of a rule's blocks and of `exclusions.toml`.
//!
//! An entry is written as the platform of its block takes it: fields, values
//! and `raw` filters of its language ([`DIALECTS`]), on the rules that take
//! one (`opentide_workspace::exclusions::takes`), on the tenants the drawn
//! configuration has, until a date that is past or far ahead. Both dates are
//! fixed, so a generator stays a function of its bytes. About one rule in five
//! and one `exclusions.toml` in five has one [`Flaw`].
//!
//! The generators draw these after every other choice, so the inputs saved
//! before read as they did.

use std::collections::BTreeMap;

use opentide_core::json::Json;
use opentide_schema::platforms::{PLATFORMS, PlatformId};
use opentide_workspace::exclusions::{Lands, Takes, lands, offered_fields, takes};

use super::config::{self, Config};
use super::{Draw, pools};
use crate::choose;

/// One rule in this many, and one `exclusions.toml`, has a [`Flaw`].
pub const FLAW_ONE_IN: u8 = 5;

/// The tenants of each platform that a configuration folder names.
pub type Tenants = BTreeMap<String, Vec<String>>;

/// The flag a shared entry picks rules by.
const FLAG: &str = "noisy";

/// Days that are past: an entry with one has expired.
const PAST: &[&str] = &["2001-01-31", "2024-02-29", "2025-06-30"];

/// Days that stay ahead.
const AHEAD: &[&str] = &["2099-12-31", "2098-01-15"];

/// What a condition compares with.
#[derive(Debug, Clone, Copy)]
pub enum Value {
    /// A string.
    Text(&'static str),
    /// A list of strings.
    Texts(&'static [&'static str]),
    /// A number.
    Number(i64),
    /// A list of numbers.
    Numbers(&'static [i64]),
}

impl Value {
    fn json(self) -> Json {
        match self {
            Self::Text(text) => Json::str(text),
            Self::Texts(list) => Json::Array(list.iter().map(|text| Json::str(*text)).collect()),
            Self::Number(number) => Json::Int(number),
            Self::Numbers(list) => Json::Array(list.iter().map(|n| Json::Int(*n)).collect()),
        }
    }
}

/// What the entries of one platform are written with.
#[derive(Debug)]
pub struct Dialect {
    /// The platform.
    pub platform: &'static str,
    /// Conditions the platform compiles: field, operator, value. `$e` in a
    /// field stands for an event variable of a YARA-L rule.
    pub conditions: &'static [(&'static str, &'static str, Value)],
    /// `raw` filters the platform takes; none for a platform with no `raw`.
    pub raw: &'static [&'static str],
    /// A field name the language takes and no catalogue has.
    pub uncatalogued: &'static str,
}

const HOSTS: &[&str] = &["BUILD-01", "build-02"];
const NETWORKS: &[&str] = &["10.20.0.0/24", "192.0.2.16/28"];
const PORTS: &[i64] = &[443, 8443];

const KQL: &[(&str, &str, Value)] = &[
    ("DeviceName", "is", Value::Text("BUILD-01")),
    ("DeviceName", "is", Value::Texts(HOSTS)),
    ("DeviceName", "starts_with", Value::Text("svc_")),
    ("DeviceName", "ends_with", Value::Text(".lab.example")),
    (
        "InitiatingProcessCommandLine",
        "contains",
        Value::Text("50%*? \"x\""),
    ),
    ("RemotePort", "is", Value::Numbers(PORTS)),
    ("RemoteIP", "cidr", Value::Texts(NETWORKS)),
    ("LocalIP", "cidr", Value::Text("2001:db8::/32")),
    (
        "AdditionalFields.user_agent",
        "contains",
        Value::Text("Qualys"),
    ),
];

const KQL_RAW: &[&str] = &[
    "| where AccountName != \"svc_scan\"",
    "| filter DeviceName !startswith \"scan-\"",
];

const ELASTIC: &[(&str, &str, Value)] = &[
    ("host.name", "is", Value::Text("BUILD-01")),
    ("host.name", "is", Value::Texts(HOSTS)),
    ("user.name", "starts_with", Value::Text("svc_")),
    ("process.command_line", "contains", Value::Text("Qualys*?")),
    ("destination.port", "is", Value::Numbers(PORTS)),
    ("source.ip", "cidr", Value::Texts(NETWORKS)),
];

/// The platforms whose entries compile, and how they are written.
pub const DIALECTS: &[Dialect] = &[
    Dialect {
        platform: "sentinel",
        conditions: KQL,
        raw: KQL_RAW,
        uncatalogued: "NoSuchColumnOfTheFuzzer",
    },
    Dialect {
        platform: "microsoft_defender",
        conditions: KQL,
        raw: KQL_RAW,
        uncatalogued: "NoSuchColumnOfTheFuzzer",
    },
    Dialect {
        platform: "splunk",
        conditions: &[
            ("dest", "is", Value::Text("BUILD-01")),
            ("dest", "is", Value::Texts(HOSTS)),
            ("user", "starts_with", Value::Text("svc_")),
            ("CommandLine", "contains", Value::Text("Qualys")),
            ("dest_port", "is", Value::Number(443)),
            ("src_ip", "cidr", Value::Texts(NETWORKS)),
            (
                "Processes{}.parent_process",
                "ends_with",
                Value::Text(".exe"),
            ),
        ],
        raw: &[
            "| search NOT (User=\"svc_scan\")",
            "| where User!=\"svc_scan\"",
        ],
        uncatalogued: "no_such_field_of_the_fuzzer",
    },
    Dialect {
        platform: "sentinel_one",
        conditions: &[
            ("endpoint.name", "is", Value::Text("BUILD-01")),
            ("endpoint.name", "is", Value::Texts(HOSTS)),
            ("src.process.user", "starts_with", Value::Text("svc_")),
            ("src.process.cmdline", "contains", Value::Text("Qualys")),
            ("dst.port.number", "is", Value::Number(443)),
            ("dst.ip.address", "cidr", Value::Texts(NETWORKS)),
        ],
        raw: &["src.process.name matches '^tmp[0-9]+'"],
        uncatalogued: "no.such.field.of.the.fuzzer",
    },
    Dialect {
        platform: "crowdstrike",
        conditions: &[
            ("ComputerName", "is", Value::Text("BUILD-01")),
            ("ComputerName", "is", Value::Texts(HOSTS)),
            ("UserName", "starts_with", Value::Text("svc_")),
            ("CommandLine", "contains", Value::Text("Qualys")),
            ("RemotePort_decimal", "is", Value::Number(443)),
            ("RemoteAddressIP4", "cidr", Value::Texts(NETWORKS)),
        ],
        raw: &["| !in(field=\"ComputerName\", values=[\"scan-*\"])"],
        uncatalogued: "NoSuchFieldOfTheFuzzer",
    },
    Dialect {
        platform: "harfanglab",
        conditions: &[
            ("Image", "ends_with", Value::Text("\\scanner.exe")),
            ("User", "starts_with", Value::Text("svc_")),
            ("CommandLine", "contains", Value::Text("50%*? \\x")),
            ("ProcessId", "is", Value::Numbers(PORTS)),
            ("ParentImage", "is", Value::Texts(HOSTS)),
        ],
        raw: &[],
        uncatalogued: "NoSuchFieldOfTheFuzzer",
    },
    Dialect {
        platform: "carbon_black_cloud",
        conditions: &[
            ("netconn_port", "is", Value::Number(443)),
            ("netconn_port", "is", Value::Numbers(PORTS)),
            ("netconn_ipv4", "cidr", Value::Texts(NETWORKS)),
            ("netconn_remote_ipv6", "cidr", Value::Text("2001:db8::/32")),
        ],
        raw: &["process_name:svchost.exe", "device_name:build\\-01"],
        uncatalogued: "no_such_field_of_the_fuzzer",
    },
    Dialect {
        platform: "elastic",
        conditions: ELASTIC,
        raw: &[],
        uncatalogued: "no.such.field.of.the.fuzzer",
    },
    Dialect {
        platform: "sysdig",
        conditions: &[
            ("proc.cmdline", "contains", Value::Text("Qualys")),
            ("container.name", "contains", Value::Text("build")),
            ("proc.pname", "contains", Value::Text("run shell")),
            ("fd.sport", "is", Value::Numbers(PORTS)),
            ("fd.snet", "cidr", Value::Texts(NETWORKS)),
        ],
        raw: &[],
        uncatalogued: "no.such.field",
    },
    Dialect {
        platform: "graylog",
        conditions: &[
            ("source", "is", Value::Text("BUILD-01")),
            ("source", "is", Value::Texts(HOSTS)),
            ("user_name", "starts_with", Value::Text("svc_")),
            ("process_path", "contains", Value::Text("50%*?")),
            ("destination_port", "is", Value::Number(443)),
        ],
        raw: &["source:scanner01", "source_ip:/10\\.20\\.0\\.[0-9]+/"],
        uncatalogued: "no_such_field_of_the_fuzzer",
    },
    Dialect {
        platform: "exabeam",
        conditions: &[
            ("dest_host", "is", Value::Text("BUILD-01")),
            ("dest_host", "is", Value::Texts(HOSTS)),
            ("user", "starts_with", Value::Text("svc_")),
            ("process_command_line", "contains", Value::Text("Qualys")),
            ("dest_port", "is", Value::Number(443)),
            ("src_ip", "cidr", Value::Texts(NETWORKS)),
        ],
        raw: &["src_ip IN \"Scanners\""],
        uncatalogued: "no_such_field_of_the_fuzzer",
    },
    Dialect {
        platform: "google_secops",
        conditions: &[
            ("$e.principal.hostname", "is", Value::Text("BUILD-01")),
            ("$e.principal.hostname", "is", Value::Texts(HOSTS)),
            (
                "$e.principal.user.userid",
                "starts_with",
                Value::Text("svc_"),
            ),
            (
                "$e.target.process.command_line",
                "contains",
                Value::Text("Qualys"),
            ),
            ("$e.target.port", "is", Value::Number(443)),
            ("any $e.principal.ip", "cidr", Value::Texts(NETWORKS)),
        ],
        raw: &["$e.principal.hostname in %scanners"],
        uncatalogued: "$e.principal.no_such_field",
    },
    Dialect {
        platform: "datadog",
        conditions: &[
            ("@http.status_code", "is", Value::Number(443)),
            ("@usr.account_id", "is", Value::Texts(&["123456789012"])),
            ("@network.client.ip", "starts_with", Value::Text("10.20.")),
            ("@network.client.ip", "cidr", Value::Texts(NETWORKS)),
            ("@http.useragent", "contains", Value::Text("50%*?")),
        ],
        raw: &["@usr.name:svc_scanner"],
        uncatalogued: "@no.such.field",
    },
];

/// The dialect of `platform`, `None` for one whose entries do not compile.
pub fn dialect(platform: &str) -> Option<&'static Dialect> {
    DIALECTS.iter().find(|one| one.platform == platform)
}

/// What is wrong with an entry, a block or `exclusions.toml`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum Flaw {
    /// A key no entry has.
    UnknownKey,
    /// A value of the wrong type.
    WrongType,
    /// Neither `match` nor `raw`.
    NoMatch,
    /// A date that is none.
    BadDate,
    /// The form before exclusions 1.0 (`query`, `tenant`): what
    /// `opentide migrate` rewrites.
    Legacy,
    /// A field that is no name of the language.
    NotAField,
    /// A field name no catalogue has.
    Uncatalogued,
    /// A tenant no platform has.
    UnknownTenant,
    /// Scoped to tenants with no `expires`; in the file, no `expires` at all.
    NoExpiry,
    /// A name used twice.
    Duplicate,
    /// A `raw` filter that does more than filter.
    NotAFilter,
    /// An entry on a rule that takes none, or on a platform that takes none.
    TakesNone,
    /// In the file, neither `rules` nor `flags`.
    NoTargets,
    /// In the file, a `match` for a platform there is not.
    UnknownPlatform,
    /// In the file, the name of an entry of the rule it targets.
    Clash,
}

impl Flaw {
    /// The flaws a block model reports: the object does not read.
    pub const SHAPE: [Flaw; 6] = [
        Flaw::UnknownKey,
        Flaw::WrongType,
        Flaw::NoMatch,
        Flaw::BadDate,
        Flaw::Legacy,
        Flaw::NotAField,
    ];
}

/// The event variable a YARA-L block's `events` reads first; `$e` else.
fn event_variable(block: &Json) -> String {
    let events = block
        .get("events")
        .and_then(Json::as_str)
        .unwrap_or_default();
    events
        .split('$')
        .skip(1)
        .find_map(|rest| {
            let end = rest.find(|c: char| !c.is_ascii_alphanumeric() && c != '_')?;
            let (name, after) = rest.split_at(end);
            after.starts_with('.').then(|| format!("${name}"))
        })
        .unwrap_or_else(|| "$e".to_owned())
}

fn condition(field: &str, operator: &str, value: Json) -> Json {
    Json::object([("field", Json::str(field)), (operator, value)])
}

/// The columns the query of a rule leaves, where its filter lands on the rows
/// the query returns: a condition is on one of them. `None` where any field
/// will do.
fn columns(platform: &str, block: &Json) -> Option<Vec<String>> {
    let id = PlatformId::parse(platform)?;
    match lands(id, Some(block)) {
        Some(Lands::Rows) => offered_fields(id, block),
        _ => None,
    }
}

/// Whether `field` is one of `columns`, or a path into one (KQL's dynamic
/// columns); any field where there are none to hold it to.
fn is_left(columns: Option<&[String]>, platform: &str, field: &str) -> bool {
    let root = field.split_once('.').map_or(field, |(root, _)| root);
    let kql = opentide_schema::objects::platform::exclusion::is_kql(platform);
    columns.is_none_or(|columns| {
        columns
            .iter()
            .any(|column| column == field || (kql && column == root))
    })
}

/// The conditions of `dialect` on a field the query of `block` leaves.
fn fitting(dialect: &Dialect, block: &Json) -> Vec<&'static (&'static str, &'static str, Value)> {
    let left = columns(dialect.platform, block);
    dialect
        .conditions
        .iter()
        .filter(|(field, ..)| is_left(left.as_deref(), dialect.platform, field))
        .collect()
}

/// Whether `filter`, a `raw` one, reads only fields the query of `block`
/// leaves. The ones a query drops columns from name one field of these.
fn reads_what_is_left(dialect: &Dialect, block: &Json, filter: &str) -> bool {
    let Some(left) = columns(dialect.platform, block) else {
        return true;
    };
    filter
        .split(|c: char| !(c.is_ascii_alphanumeric() || c == '.' || c == '_'))
        .any(|word| left.iter().any(|column| column == word))
}

/// One or two conditions of the platform, on different fields: fields the
/// query leaves ([`columns`]). With `keys`, on those alone (a rule that takes
/// an entry on its keys only).
fn conditions(
    draw: &mut Draw<'_, '_>,
    dialect: &Dialect,
    block: &Json,
    keys: Option<&[String]>,
) -> Json {
    let secops = dialect.platform == "google_secops";
    if let Some(keys) = keys {
        let key = draw.pick_ref(keys);
        let field = if secops {
            format!("{key}.principal.hostname")
        } else {
            key.clone()
        };
        return Json::Array(vec![condition(&field, "is", Json::str("BUILD-01"))]);
    }
    let variable = event_variable(block);
    let written = |field: &str| field.replace("$e", &variable);
    // A block with none takes no entry ([`taken`]): a flawed one takes any.
    let mut fits = fitting(dialect, block);
    if fits.is_empty() {
        fits = dialect.conditions.iter().collect();
    }
    let &&(field, operator, value) = draw.pick_ref(&fits);
    let mut list = vec![condition(&written(field), operator, value.json())];
    // CQL joins no function to a filter: a `cidr` stands alone.
    let alone = dialect.platform == "crowdstrike" && operator == "cidr";
    if draw.chance(1, 3) {
        let &&(other, operator, value) = draw.pick_ref(&fits);
        let joins = !(dialect.platform == "crowdstrike" && operator == "cidr");
        if other != field && !alone && joins {
            list.push(condition(&written(other), operator, value.json()));
        }
    }
    Json::Array(list)
}

/// What an entry is written for.
struct On<'a> {
    dialect: &'a Dialect,
    block: &'a Json,
    tenants: &'a [String],
    keys: Option<&'a [String]>,
}

/// Whether the block's platform and kind of rule take a `raw` filter.
fn raws(on: &On<'_>) -> Vec<String> {
    let esql = on.block.get("type").and_then(Json::as_str) == Some("esql");
    let variable = event_variable(on.block);
    let raws: &[&str] = match on.dialect.platform {
        _ if on.keys.is_some() => &[],
        "elastic" if esql => &["| WHERE user.name != \"svc_scan\""],
        _ => on.dialect.raw,
    };
    raws.iter()
        .filter(|raw| reads_what_is_left(on.dialect, on.block, raw))
        .map(|raw| raw.replace("$e.", &format!("{variable}.")))
        .collect()
}

/// One valid entry called `name`.
fn entry(draw: &mut Draw<'_, '_>, on: &On<'_>, name: &str) -> Json {
    let mut entry = Json::object([
        ("name", Json::str(name)),
        (
            "reason",
            Json::Str(draw.text().replace(['\n', '\t'], " ") + "."),
        ),
        ("owner", Json::str(draw.word())),
    ]);
    let Json::Object(map) = &mut entry else {
        return entry;
    };
    let scoped = !on.tenants.is_empty() && draw.chance(1, 3);
    if scoped {
        let tenant = draw.pick_ref(on.tenants).clone();
        map.insert("tenants".to_owned(), Json::Array(vec![Json::Str(tenant)]));
    }
    if scoped || draw.flip() {
        let day = choose!(*draw;
            2 => draw.pick(AHEAD),
            else 1 => draw.pick(PAST),
        );
        map.insert("expires".to_owned(), Json::str(day));
    }
    if draw.chance(1, 4) {
        map.insert("ticket".to_owned(), Json::Str(draw.url()));
    }
    if draw.chance(1, 8) {
        map.insert("enabled".to_owned(), Json::Bool(false));
    }
    let raws = raws(on);
    if !raws.is_empty() && draw.chance(1, 4) {
        let kql = opentide_schema::objects::platform::exclusion::is_kql(on.dialect.platform);
        let bound_fits = reads_what_is_left(on.dialect, on.block, "DeviceName");
        if kql && bound_fits && draw.chance(1, 3) {
            // A name of its own: two entries bind no name to two values.
            let bound = format!("Excluded_{}", name.replace('-', "_"));
            map.insert(
                "raw".to_owned(),
                Json::Str(format!("| where DeviceName != {bound}")),
            );
            map.insert(
                "let".to_owned(),
                Json::object([(bound, Json::str("build-agent-01"))]),
            );
        } else {
            map.insert("raw".to_owned(), Json::Str(draw.pick_ref(&raws).clone()));
        }
    } else {
        let list = conditions(draw, on.dialect, on.block, on.keys);
        map.insert("match".to_owned(), list);
    }
    entry
}

/// The entry of the form before exclusions 1.0 (`query`, `tenant`).
fn legacy(draw: &mut Draw<'_, '_>, tenants: &[String]) -> Json {
    let mut old = Json::object([
        ("query", Json::str(draw.pick(KQL_RAW))),
        ("reason", Json::str("Accounts of the scanner.")),
    ]);
    if let Json::Object(map) = &mut old
        && draw.flip()
    {
        let tenant = if tenants.is_empty() {
            "prod".to_owned()
        } else {
            draw.pick_ref(tenants).clone()
        };
        map.insert("tenant".to_owned(), Json::Str(tenant));
    }
    old
}

/// Sets the field of the first condition of `entry`, giving it one if it has
/// none.
fn set_field(entry: &mut Json, field: &str) {
    if let Json::Object(map) = entry {
        map.shift_remove("raw");
        map.shift_remove("let");
        map.insert(
            "match".to_owned(),
            Json::Array(vec![condition(field, "is", Json::str("BUILD-01"))]),
        );
    }
}

/// Gives `list`, the entries of a block, the flaw: in its first entry, or one
/// more entry.
fn spoil(draw: &mut Draw<'_, '_>, flaw: Flaw, on: &On<'_>, list: &mut Vec<Json>) {
    if flaw == Flaw::Legacy {
        list.push(legacy(draw, on.tenants));
        return;
    }
    if list.is_empty() {
        list.push(entry(draw, on, "own-spoiled"));
    }
    if flaw == Flaw::Duplicate {
        let again = list[0].clone();
        list.push(again);
        return;
    }
    if flaw == Flaw::NotAField {
        set_field(&mut list[0], "no field!");
        return;
    }
    if flaw == Flaw::Uncatalogued {
        let variable = event_variable(on.block);
        set_field(
            &mut list[0],
            &on.dialect.uncatalogued.replace("$e", &variable),
        );
        return;
    }
    let Some(Json::Object(map)) = list.first_mut() else {
        return;
    };
    match flaw {
        Flaw::UnknownKey => {
            map.insert("unknown_field".to_owned(), Json::Int(1));
        }
        Flaw::WrongType => {
            let (key, value) = choose!(*draw;
                1 => ("enabled", Json::str("maybe")),
                1 => ("tenants", Json::Int(1)),
                1 => ("reason", Json::Bool(true)),
                else 1 => ("match", Json::object([("field", Json::str("x"))])),
            );
            map.insert(key.to_owned(), value);
        }
        Flaw::NoMatch => {
            map.shift_remove("match");
            map.shift_remove("raw");
            map.shift_remove("let");
        }
        Flaw::BadDate => {
            map.insert("expires".to_owned(), Json::str("2099-13-40"));
        }
        Flaw::UnknownTenant => {
            let nobody = Json::Array(vec![Json::str("nobody")]);
            map.insert("tenants".to_owned(), nobody);
            map.insert("expires".to_owned(), Json::str(AHEAD[0]));
        }
        Flaw::NoExpiry => {
            let tenant = on.tenants.first().map_or("nobody", String::as_str);
            map.insert("tenants".to_owned(), Json::Array(vec![Json::str(tenant)]));
            map.shift_remove("expires");
        }
        Flaw::NotAFilter => {
            map.shift_remove("match");
            map.shift_remove("let");
            map.insert(
                "raw".to_owned(),
                Json::str("| summarize count() by Computer"),
            );
        }
        _ => {}
    }
}

/// A flaw a block's list can have.
fn block_flaw(draw: &mut Draw<'_, '_>) -> Flaw {
    choose!(*draw;
        1 => Flaw::UnknownKey,
        1 => Flaw::WrongType,
        1 => Flaw::NoMatch,
        1 => Flaw::BadDate,
        3 => Flaw::Legacy,
        1 => Flaw::NotAField,
        2 => Flaw::Uncatalogued,
        1 => Flaw::UnknownTenant,
        1 => Flaw::NoExpiry,
        1 => Flaw::Duplicate,
        1 => Flaw::NotAFilter,
        else 2 => Flaw::TakesNone,
    )
}

fn blocks(rule: &mut Json) -> Option<&mut opentide_core::json::Object> {
    let Json::Object(root) = rule else {
        return None;
    };
    match root.get_mut("configurations") {
        Some(Json::Object(blocks)) => Some(blocks),
        _ => None,
    }
}

/// Gives the rule a block of a drawn platform, when it has none of it: one of
/// the platforms that compile entries, or, for [`Flaw::TakesNone`], any.
fn add_block(draw: &mut Draw<'_, '_>, rule: &mut Json, any: bool) {
    let platform = if any {
        draw.pick(PLATFORMS).id
    } else {
        draw.pick_ref(DIALECTS).platform
    };
    let pool = pools::blocks_of(platform);
    if let Some(blocks) = blocks(rule)
        && !pool.is_empty()
        && !blocks.contains_key(platform)
    {
        blocks.insert(platform.to_owned(), draw.pick_ref(pool).clone());
    }
}

/// What a valid entry can be written for on `block` of `platform`: `None`
/// for nothing, else the keys it must be on, none for any field. A query that
/// leaves no field the dialect writes takes nothing here.
fn taken(platform: &str, block: &Json) -> Option<Vec<String>> {
    let keys = match takes(PlatformId::parse(platform)?, Some(block)) {
        Takes::Every => Vec::new(),
        Takes::Keys(keys) => keys,
        Takes::None(_) => return None,
    };
    let dialect = dialect(platform)?;
    (!keys.is_empty() || !fitting(dialect, block).is_empty()).then_some(keys)
}

/// Writes `exclusions` on some blocks of `rule`, on the tenants of `tenants`;
/// with `flaw`, one list has it. Returns the platform of the list that has
/// the flaw.
pub fn on_rule(
    draw: &mut Draw<'_, '_>,
    rule: &mut Json,
    tenants: &Tenants,
    flaw: Option<Flaw>,
) -> Option<String> {
    let mut spoiled = None;
    let mut wanted = flaw;
    let blocks = blocks(rule)?;
    let platforms: Vec<String> = blocks.iter().map(|(name, _)| name.clone()).collect();
    for platform in platforms {
        let Some(Json::Object(block)) = blocks.get_mut(&platform) else {
            continue;
        };
        let written = Json::Object(block.clone());
        let taken = taken(&platform, &written);
        // A platform that takes none is written as the first dialect does.
        let dialect = dialect(&platform).unwrap_or(&DIALECTS[0]);
        let on = On {
            dialect,
            block: &written,
            tenants: tenants.get(&platform).map_or(&[], Vec::as_slice),
            keys: taken.as_deref().filter(|keys| !keys.is_empty()),
        };
        let fits = match wanted {
            Some(Flaw::TakesNone) => taken.is_none(),
            Some(Flaw::Legacy | Flaw::NotAFilter) => {
                opentide_schema::objects::platform::exclusion::is_kql(&platform)
            }
            Some(_) => taken.is_some(),
            None => false,
        };
        let mut list = Vec::new();
        if taken.is_some() && draw.chance(3, 4) {
            for n in 0..=draw.below(2) {
                let name = format!("own-{}-{n}", draw.word());
                list.push(entry(draw, &on, &name));
            }
        }
        if fits && let Some(flaw) = wanted.take() {
            if flaw == Flaw::TakesNone {
                list.push(entry(draw, &on, "own-refused"));
            } else {
                spoil(draw, flaw, &on, &mut list);
            }
            spoiled = Some(platform.clone());
        }
        // What a block of the pool wrote names tenants no drawn folder has.
        if list.is_empty() {
            block.shift_remove("exclusions");
        } else {
            block.insert("exclusions".to_owned(), Json::Array(list));
        }
    }
    spoiled
}

/// A rule's `metadata.uuid`.
fn uuid_of(rule: &Json) -> Option<&str> {
    rule.get("metadata")?.get("uuid")?.as_str()
}

/// The entries of `exclusions.toml` that target `rule`, and the platforms of
/// their `match`; the rule gains the flag when they pick it by one.
fn shared_entry(
    draw: &mut Draw<'_, '_>,
    rule: &mut Json,
    tenants: &Tenants,
    name: &str,
) -> Option<Json> {
    let uuid = uuid_of(rule)?.to_owned();
    let blocks = blocks(rule)?;
    let by_flag = draw.chance(1, 4);
    let mut matched = opentide_core::json::Object::new();
    let mut known: Vec<String> = Vec::new();
    let mut statuses: Vec<String> = Vec::new();
    for (platform, block) in blocks.iter_mut() {
        let Some(dialect) = dialect(platform) else {
            continue;
        };
        let written = block.clone();
        let Some(keys) = taken(platform, &written) else {
            continue;
        };
        if !matched.is_empty() && !draw.flip() {
            continue;
        }
        let keys = Some(keys.as_slice()).filter(|keys| !keys.is_empty());
        let list = conditions(draw, dialect, &written, keys);
        matched.insert(platform.clone(), list);
        known.extend(tenants.get(platform).into_iter().flatten().cloned());
        if let Json::Object(block) = block {
            if let Some(status) = block.get("status").and_then(Json::as_str) {
                statuses.push(status.to_owned());
            }
            if by_flag {
                block.insert("flags".to_owned(), Json::Array(vec![Json::str(FLAG)]));
            }
        }
    }
    if matched.is_empty() {
        return None;
    }
    let mut picks = if by_flag {
        Json::object([("flags", Json::Array(vec![Json::str(FLAG)]))])
    } else {
        Json::object([("rules", Json::Array(vec![Json::Str(uuid)]))])
    };
    if let Json::Object(picks) = &mut picks {
        if !known.is_empty() && draw.chance(1, 4) {
            let tenant = draw.pick_ref(&known).clone();
            picks.insert("tenants".to_owned(), Json::Array(vec![Json::Str(tenant)]));
        }
        if !statuses.is_empty() && draw.chance(1, 4) {
            let status = draw.pick_ref(&statuses).clone();
            picks.insert("status".to_owned(), Json::Array(vec![Json::Str(status)]));
        }
    }
    let day = choose!(*draw;
        2 => draw.pick(AHEAD),
        else 1 => draw.pick(PAST),
    );
    let mut entry = Json::object([
        ("name", Json::str(name)),
        ("reason", Json::str("The vulnerability scanner.")),
        ("owner", Json::str(draw.word())),
        ("expires", Json::str(day)),
    ]);
    if let Json::Object(map) = &mut entry {
        if draw.chance(1, 4) {
            map.insert("ticket".to_owned(), Json::Str(draw.url()));
        }
        if draw.chance(1, 8) {
            map.insert("enabled".to_owned(), Json::Bool(false));
        }
        map.insert("conditions".to_owned(), picks);
        map.insert("match".to_owned(), Json::Object(matched));
    }
    Some(entry)
}

/// A flaw `exclusions.toml` can have.
fn file_flaw(draw: &mut Draw<'_, '_>) -> Flaw {
    choose!(*draw;
        1 => Flaw::UnknownKey,
        1 => Flaw::WrongType,
        1 => Flaw::NoExpiry,
        1 => Flaw::NoTargets,
        1 => Flaw::UnknownPlatform,
        1 => Flaw::Duplicate,
        1 => Flaw::UnknownTenant,
        1 => Flaw::Uncatalogued,
        else 1 => Flaw::Clash,
    )
}

/// The name of the first entry a rule's block writes.
fn first_own_name(rules: &[&mut Json]) -> Option<String> {
    rules.iter().find_map(|rule| {
        let Some(Json::Object(blocks)) = rule.get("configurations") else {
            return None;
        };
        blocks.values().find_map(|block| {
            let name = block.get("exclusions")?.as_array()?.first()?.get("name")?;
            name.as_str().map(str::to_owned)
        })
    })
}

/// Gives the entries of the file the flaw.
fn spoil_file(flaw: Flaw, own: Option<String>, entries: &mut Vec<Json>) {
    if flaw == Flaw::Duplicate {
        let again = entries[0].clone();
        entries.push(again);
        return;
    }
    let Some(Json::Object(map)) = entries.first_mut() else {
        return;
    };
    match flaw {
        Flaw::UnknownKey => {
            map.insert("unknown_field".to_owned(), Json::Int(1));
        }
        Flaw::WrongType => {
            map.insert("enabled".to_owned(), Json::str("maybe"));
        }
        Flaw::NoExpiry => {
            map.shift_remove("expires");
        }
        Flaw::NoTargets => {
            map.shift_remove("conditions");
        }
        Flaw::UnknownPlatform => {
            if let Some(Json::Object(matched)) = map.get_mut("match") {
                let list = condition("x", "is", Json::str("x"));
                matched.insert("no_such_platform".to_owned(), Json::Array(vec![list]));
            }
        }
        Flaw::UnknownTenant => {
            if let Some(Json::Object(picks)) = map.get_mut("conditions") {
                let nobody = Json::Array(vec![Json::str("nobody")]);
                picks.insert("tenants".to_owned(), nobody);
            }
        }
        Flaw::Uncatalogued => {
            if let Some(Json::Object(matched)) = map.get_mut("match") {
                for (platform, list) in matched.iter_mut() {
                    if let Some(dialect) = dialect(platform)
                        && platform != "google_secops"
                    {
                        let unknown = condition(dialect.uncatalogued, "is", Json::str("x"));
                        *list = Json::Array(vec![unknown]);
                    }
                }
            }
        }
        Flaw::Clash => {
            if let Some(own) = own {
                map.insert("name".to_owned(), Json::Str(own));
            }
        }
        _ => {}
    }
}

/// The tree of an `exclusions.toml` over `rules`: an entry for some of them,
/// by uuid or by flag. `None` when no rule has a block that takes every
/// entry or some. With `flaw`, the first entry has it.
pub fn file(
    draw: &mut Draw<'_, '_>,
    rules: &mut [&mut Json],
    tenants: &Tenants,
    flaw: Option<Flaw>,
) -> Option<Json> {
    let mut entries = Vec::new();
    for (n, rule) in rules.iter_mut().enumerate() {
        if entries.is_empty() || draw.flip() {
            let name = format!("shared-{}-{n}", draw.word());
            entries.extend(shared_entry(draw, rule, tenants, &name));
        }
    }
    if entries.is_empty() {
        return None;
    }
    if let Some(flaw) = flaw {
        spoil_file(flaw, first_own_name(rules), &mut entries);
    }
    let mut file = Json::object::<String>([]);
    if let Json::Object(map) = &mut file {
        if draw.chance(1, 4) {
            map.insert("schema".to_owned(), Json::str("exclusions.policy::1.0"));
        }
        if draw.chance(1, 4) {
            // A long `warn_before` is how an entry is about to expire on any
            // day the input runs.
            let warn = draw.pick(&["14d", "36500d"]);
            map.insert(
                "settings".to_owned(),
                Json::object([
                    ("max_lifetime", Json::str("36500d")),
                    ("warn_before", Json::str(warn)),
                ]),
            );
        }
        map.insert("exclusions".to_owned(), Json::Array(entries));
    }
    Some(file)
}

/// The tenants the platform files of `config` name.
pub fn tenants_of(config: &Config) -> Tenants {
    let mut tenants = Tenants::new();
    for file in &config.files {
        let Some(platform) = file
            .path
            .strip_prefix("platforms/")
            .and_then(|path| path.strip_suffix(".toml"))
        else {
            continue;
        };
        let names = file.value.get("tenants").and_then(Json::as_array);
        let names: Vec<String> = names
            .into_iter()
            .flatten()
            .filter_map(|tenant| tenant.get("name")?.as_str().map(str::to_owned))
            .collect();
        tenants.insert(platform.to_owned(), names);
    }
    tenants
}

/// Enables the platforms of `rules`' blocks that `config` has no file for,
/// each with one tenant: a platform that is off compiles nothing, and an
/// entry names only a tenant there is.
fn enable(draw: &mut Draw<'_, '_>, rules: &[&mut Json], config: &mut Config) {
    for rule in rules {
        let Some(Json::Object(blocks)) = rule.get("configurations") else {
            continue;
        };
        for (platform, block) in blocks {
            let path = format!("platforms/{platform}.toml");
            if PlatformId::parse(platform).is_none()
                || dialect(platform).is_none()
                || block.get("enabled") == Some(&Json::Bool(false))
                || config.text(&path).is_some()
            {
                continue;
            }
            let file = config::enabled_platform(draw, platform);
            config.files.push(config::render_file(&path, file));
        }
    }
}

/// What [`add`] made wrong.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct Added {
    /// The rule whose list has a flaw, by its place in `rules`, and the flaw.
    pub rule: Option<(usize, Flaw)>,
    /// The flaw of `exclusions.toml`, when it has one.
    pub file: Option<Flaw>,
}

/// Exclusions for a workspace: entries on the blocks of `rules`, an
/// `exclusions.toml` over them one time in two, and their platforms enabled.
/// A rule in three gains one more block, so that every platform's entries are
/// drawn often.
pub fn add(draw: &mut Draw<'_, '_>, rules: &mut [&mut Json], config: &mut Config) -> Added {
    let mut added = Added::default();
    let flawed = draw.chance(1, FLAW_ONE_IN).then(|| block_flaw(draw));
    for rule in rules.iter_mut() {
        if draw.chance(1, 3) || blocks(rule).is_some_and(|blocks| blocks.is_empty()) {
            add_block(draw, rule, false);
        }
    }
    if flawed == Some(Flaw::TakesNone)
        && let Some(rule) = rules.first_mut()
    {
        add_block(draw, rule, true);
    }
    enable(draw, rules, config);
    let tenants = tenants_of(config);
    let mut wanted = flawed;
    for (at, rule) in rules.iter_mut().enumerate() {
        if on_rule(draw, rule, &tenants, wanted).is_some() {
            added.rule = wanted.take().map(|flaw| (at, flaw));
        }
    }
    if draw.flip() {
        let flaw = draw.chance(1, FLAW_ONE_IN).then(|| file_flaw(draw));
        if let Some(tree) = file(draw, rules, &tenants, flaw) {
            let path = opentide_schema::configuration::exclusions::FILE;
            config.files.retain(|file| file.path != path);
            config.files.push(config::render_file(path, tree));
            added.file = flaw;
        }
    }
    added
}

/// Exclusions for one object file, with no configuration: entries on the
/// blocks of a rule, and one time in [`FLAW_ONE_IN`] a flaw its model
/// reports. Returns the platform of the list that has it, and the flaw.
pub fn alone(draw: &mut Draw<'_, '_>, rule: &mut Json) -> Option<(String, Flaw)> {
    let flaw = draw.chance(1, FLAW_ONE_IN).then(|| draw.pick(&Flaw::SHAPE));
    if blocks(rule).is_some_and(|blocks| blocks.is_empty()) {
        add_block(draw, rule, false);
    }
    // The old form is KQL's: the flaw needs a block of it.
    if flaw == Some(Flaw::Legacy)
        && let Some(blocks) = blocks(rule)
        && !blocks.contains_key("sentinel")
        && let Some(block) = pools::blocks_of("sentinel").first()
    {
        blocks.insert("sentinel".to_owned(), block.clone());
    }
    let spoiled = on_rule(draw, rule, &Tenants::new(), flaw);
    spoiled.zip(flaw)
}

#[cfg(test)]
mod tests {
    use std::collections::BTreeSet;

    use arbitrary::Unstructured;

    use super::*;
    use crate::generate::objects;

    /// `len` pseudo-random bytes from `seed` (xorshift): the same on every run.
    fn seeded(seed: u32) -> Vec<u8> {
        let mut state = u64::from(seed).wrapping_mul(0x9E37_79B9_7F4A_7C15) | 1;
        (0..1024)
            .map(|_| {
                state ^= state << 13;
                state ^= state >> 7;
                state ^= state << 17;
                state.to_be_bytes()[4]
            })
            .collect()
    }

    /// Two rules with their exclusions and the configuration, a rule alone
    /// and its flaw, as `seed` draws them.
    fn drawn(seed: u32) -> (Vec<Json>, Config, Added, Json, Option<(String, Flaw)>) {
        let data = seeded(seed);
        let mut u = Unstructured::new(&data);
        let mut draw = Draw::new(&mut u);
        let mut first = objects::rule(&mut draw, true);
        let mut second = objects::rule(&mut draw, false);
        let mut config = Config::default();
        let added = add(&mut draw, &mut [&mut first, &mut second], &mut config);
        let mut third = objects::rule(&mut draw, true);
        let flaw = alone(&mut draw, &mut third);
        (vec![first, second], config, added, third, flaw)
    }

    /// Every alternative of every `choose!` of this file is written
    /// (`generate::choose`).
    #[test]
    fn every_alternative_of_every_choice_is_written() {
        crate::generate::choose::census::assert_every_alternative(
            file!(),
            include_str!("exclusions.rs"),
            0x4f58_4c5f_862a_4519,
            |written| {
                for seed in 0..3_000 {
                    let (rules, config, _, alone, _) = drawn(seed);
                    let files: Vec<&str> =
                        config.files.iter().map(|file| file.text.as_str()).collect();
                    written.add(&(rules, files, alone));
                }
            },
        );
    }

    /// The entries of `block` in every list of `rule`.
    fn entries(rule: &Json) -> Vec<(String, Json)> {
        let blocks = rule.get("configurations").and_then(Json::as_object);
        blocks
            .into_iter()
            .flatten()
            .flat_map(|(platform, block)| {
                let list = block.get("exclusions").and_then(Json::as_array);
                list.into_iter()
                    .flatten()
                    .map(|entry| (platform.clone(), entry.clone()))
            })
            .collect()
    }

    #[test]
    fn the_spread_writes_the_entries_of_every_platform_every_key_and_every_flaw() {
        let (mut platforms, mut keys, mut shared) =
            (BTreeSet::new(), BTreeSet::new(), BTreeSet::new());
        let (mut rule_flaws, mut file_flaws, mut alone_flaws) =
            (BTreeSet::new(), BTreeSet::new(), BTreeSet::new());
        let (mut past, mut ahead) = (false, false);
        for seed in 0..3_000 {
            let (rules, config, added, _, flaw) = drawn(seed);
            rule_flaws.extend(added.rule.map(|(_, flaw)| flaw));
            file_flaws.extend(added.file);
            alone_flaws.extend(flaw.map(|(_, flaw)| flaw));
            for (platform, entry) in rules.iter().flat_map(entries) {
                platforms.insert(platform);
                keys.extend(
                    entry
                        .as_object()
                        .into_iter()
                        .flatten()
                        .map(|(k, _)| k.clone()),
                );
                let day = entry.get("expires").and_then(Json::as_str);
                past |= day.is_some_and(|day| PAST.contains(&day));
                ahead |= day.is_some_and(|day| AHEAD.contains(&day));
            }
            let path = opentide_schema::configuration::exclusions::FILE;
            if let Some(file) = config.files.iter().find(|file| file.path == path) {
                let list = file.value.get("exclusions").and_then(Json::as_array);
                for entry in list.into_iter().flatten() {
                    let picks = entry.get("conditions").and_then(Json::as_object);
                    shared.extend(picks.into_iter().flatten().map(|(k, _)| k.clone()));
                }
            }
        }
        for dialect in DIALECTS {
            assert!(platforms.contains(dialect.platform), "{}", dialect.platform);
        }
        for key in [
            "name", "reason", "owner", "expires", "ticket", "enabled", "tenants", "match", "raw",
            "let", "query",
        ] {
            assert!(keys.contains(key), "{key}: {keys:?}");
        }
        let picks: Vec<&str> = shared.iter().map(String::as_str).collect();
        assert_eq!(picks, ["flags", "rules", "status", "tenants"]);
        assert!(past && ahead);
        assert_eq!(rule_flaws.len(), 12, "{rule_flaws:?}");
        assert_eq!(file_flaws.len(), 9, "{file_flaws:?}");
        assert_eq!(alone_flaws, Flaw::SHAPE.into_iter().collect());
    }

    #[test]
    fn a_dialect_is_of_a_platform_that_compiles_entries() {
        for platform in PLATFORMS {
            let id = PlatformId::parse(platform.id).expect("a registry platform");
            let compiles = opentide_workspace::exclusions::compiles(id);
            assert_eq!(dialect(platform.id).is_some(), compiles, "{}", platform.id);
        }
    }

    #[test]
    fn a_yara_l_condition_is_on_the_event_variable_the_rule_reads() {
        let block = |events: &str| Json::object([("events", Json::str(events))]);
        assert_eq!(event_variable(&block("$logon.x = 1")), "$logon");
        assert_eq!(event_variable(&block("$a = $b $c.x = 1")), "$c");
        assert_eq!(event_variable(&block("no variable")), "$e");
    }

    #[test]
    fn the_tenants_of_a_configuration_are_those_of_its_platform_files() {
        let tenant = |name: &str| Json::object([("name", Json::str(name))]);
        let config = Config {
            files: vec![
                config::render_file(
                    "platforms/splunk.toml",
                    Json::object([("tenants", Json::Array(vec![tenant("a"), tenant("b")]))]),
                ),
                config::render_file("deployment.toml", Json::object::<String>([])),
            ],
            fault: None,
        };
        let tenants = tenants_of(&config);
        assert_eq!(tenants.len(), 1);
        assert_eq!(tenants["splunk"], ["a", "b"]);
    }
}
