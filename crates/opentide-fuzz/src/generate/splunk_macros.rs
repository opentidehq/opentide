//! The search macros of `platforms/splunk.toml` (splunk-macros-1.0, #3554):
//! its `[[tenants]]`, then `[[macros]]` entries that name those tenants, call
//! one another (arguments substituted, `iseval` ones), and share by app or
//! globally; the searches that call them; and a tenant's snapshot
//! (`.opentide/catalogs/splunk/<tenant>/`).
//!
//! [`file()`] draws one file. One file in four breaks one constraint the
//! reader checks (an unknown key, an unknown tenant, a name that is no macro
//! name, a macro that calls itself, a string left open); the rest read
//! without an issue, and [`File`] says which entries they hold. [`search`]
//! draws a search over the entries, and [`snapshot`] the two files of a
//! tenant's snapshot.
//!
//! The nightly's reach of 2026-12-18 (#3733): the macros landed in
//! `opentide-core`, `opentide-analysis` and `opentide-workspace` with no
//! target that wrote one, and the three crates' reach fell below the ratchet.

use super::Draw;
use crate::choose;

/// The tenants the file configures (`[[tenants]]`) with their `setup.app`.
pub const TENANTS: [(&str, &str); 3] = [
    ("splunk-prod", "search"),
    ("splunk-lab", "SplunkEnterpriseSecurity"),
    ("eu", "search"),
];

/// The names macros take. The first two are in the bundled catalogue, so a
/// call to one that no entry defines still resolves.
const NAMES: [&str; 8] = [
    "drop_dm_object_name",
    "security_content_ctime",
    "sec_index",
    "get_user",
    "is_admin",
    "fmt_time",
    "lookup_asset",
    "exclude_known",
];

/// The argument names.
const ARGS: [&str; 4] = ["field", "value", "n", "span"];

/// The apps an entry may be written to.
const APPS: [&str; 3] = ["search", "SplunkEnterpriseSecurity", "DA-ESS-ContentUpdate"];

/// One entry the file writes: what the reader must give back for it.
#[derive(Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct Written {
    /// Its name.
    pub name: String,
    /// Its arguments.
    pub args: Vec<String>,
    /// Whether it is enabled.
    pub enabled: bool,
}

/// A drawn `splunk.toml`.
#[derive(Clone, Debug, Default, PartialEq, Eq, Hash)]
pub struct File {
    /// The text.
    pub text: String,
    /// The tenants its `[[tenants]]` configure, with their apps.
    pub tenants: Vec<(String, String)>,
    /// The entries, in the order written.
    pub entries: Vec<Written>,
    /// Whether one constraint is broken on purpose: then the reader has at
    /// least one issue; otherwise none, and gives back [`File::entries`].
    pub fault: bool,
}

/// A TOML basic string holding `value`: quotes and backslashes escaped.
fn basic(value: &str) -> String {
    let mut out = String::from("\"");
    for c in value.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

/// A string of TOML holding `value`, in one of its forms (a literal one
/// needs no `'` and no line break in `value`).
fn string(draw: &mut Draw<'_, '_>, value: &str) -> String {
    if value.contains(['\'', '\n']) {
        return basic(value);
    }
    choose!(*draw;
        4 => basic(value),
        2 => format!("'{value}'"),
        1 => format!("\"\"\"{}\"\"\"", value.replace('\\', "\\\\").replace('"', "\\\"")),
        else 1 => format!("'''{value}'''"),
    )
}

/// What an entry's definition may call: the entries written before it, as
/// (name, arity). A call to a later one, or to itself, is a cycle in the
/// making: only a fault writes one.
struct Scope {
    earlier: Vec<(String, usize)>,
}

/// One piece of a definition's text: SPL, an argument's placeholder, a call.
fn piece(draw: &mut Draw<'_, '_>, scope: &Scope, args: &[String]) -> String {
    let arg = if args.is_empty() {
        "main".to_owned()
    } else {
        format!("${}$", args[draw.below(args.len())])
    };
    let call = if scope.earlier.is_empty() {
        // Nothing before it to call: the catalogue's `drop_dm_object_name` is
        // among the names an entry may define later, so no call to it here.
        "| table _time host user".to_owned()
    } else {
        let (name, arity) = scope.earlier[draw.below(scope.earlier.len())].clone();
        let values: Vec<String> = (0..arity).map(|_| call_argument(draw, args)).collect();
        if arity == 0 {
            format!("`{name}`")
        } else {
            format!("`{name}({})`", values.join(", "))
        }
    };
    choose!(*draw;
        3 => format!("index={arg}"),
        3 => format!("{arg}=\"*admin*\""),
        3 => call,
        2 => format!("| stats count by {arg}"),
        2 => format!("| where count > {}", draw.range(0, 99)),
        2 => format!("| eval seen=if(isnull({arg}), 0, 1)"),
        1 => "| rename user AS \"Account Name\"".to_owned(),
        1 => "| bin _time span=5m".to_owned(),
        else 1 => "NOT [| inputlookup known_hosts.csv | fields host]".to_owned(),
    )
}

/// One argument of a call: a word, a number, a quoted string, or a
/// placeholder of the entry's own.
fn call_argument(draw: &mut Draw<'_, '_>, own: &[String]) -> String {
    let own_arg = if own.is_empty() {
        "Processes".to_owned()
    } else {
        format!("${}$", own[draw.below(own.len())])
    };
    choose!(*draw;
        3 => draw.word().to_owned(),
        2 => draw.range(0, 99).to_string(),
        2 => "\"a, b\"".to_owned(),
        1 => own_arg,
        else 1 => "\"say \\\"hi\\\"\"".to_owned(),
    )
}

/// A definition of one to four pieces.
fn definition(draw: &mut Draw<'_, '_>, scope: &Scope, args: &[String]) -> String {
    let count = draw.range(1, 4);
    let mut out = String::new();
    for at in 0..count {
        if at > 0 {
            out.push(' ');
        }
        out.push_str(&piece(draw, scope, args));
    }
    out
}

/// The `tenants` array of an entry: one or more of the configured ones.
fn tenants(draw: &mut Draw<'_, '_>, configured: &[(String, String)]) -> String {
    let first = draw.below(configured.len().max(1));
    let named: Vec<String> = configured
        .iter()
        .enumerate()
        .filter(|(at, _)| *at == first || draw.chance(1, 3))
        .map(|(_, (tenant, _))| basic(tenant))
        .collect();
    format!("[{}]", named.join(", "))
}

/// One entry. `fault` is the constraint it breaks, when it breaks one.
fn entry(
    draw: &mut Draw<'_, '_>,
    configured: &[(String, String)],
    scope: &mut Scope,
    out: &mut File,
    fault: Option<u8>,
) {
    // A name is written once: a second entry of one name and arity would be
    // `splunk_macro_duplicate` on a tenant they share.
    let name = NAMES[draw.below(NAMES.len())].to_owned();
    let taken = out.entries.iter().any(|e| e.name == name);
    let arity = usize::try_from(draw.range(0, 3)).unwrap_or(0);
    let arity = if taken { arity.max(1) } else { arity };
    let args: Vec<String> = ARGS.iter().take(arity).map(|a| (*a).to_owned()).collect();
    let clash = out
        .entries
        .iter()
        .any(|e| e.name == name && e.args.len() == args.len());
    if clash {
        return;
    }
    let mut text = String::from("\n[[macros]]\n");
    let shown_name = if fault == Some(2) {
        "bad name".to_owned()
    } else {
        name.clone()
    };
    text.push_str(&format!("name = {}\n", string(draw, &shown_name)));
    if !args.is_empty() {
        let items: Vec<String> = args.iter().map(|a| basic(a)).collect();
        text.push_str(&format!("args = [{}]\n", items.join(", ")));
    }
    let mut definition = definition(draw, scope, &args);
    if fault == Some(3) {
        // A call to itself: a cycle.
        let own: Vec<String> = (0..arity).map(|_| "x".to_owned()).collect();
        definition = if arity == 0 {
            format!("`{name}`")
        } else {
            format!("`{name}({})`", own.join(", "))
        };
    }
    let definition_text = if fault == Some(4) {
        format!("\"{definition}")
    } else {
        string(draw, &definition)
    };
    text.push_str(&format!("definition = {definition_text}\n"));
    if draw.chance(1, 5) {
        text.push_str("iseval = true\n");
    }
    if draw.chance(1, 4) {
        text.push_str(&format!(
            "validation = {}\nerrormsg = \"The value must be positive.\"\n",
            basic("isnum($value$)")
        ));
    }
    if draw.chance(1, 3) {
        text.push_str("description = \"Owner: detection engineering.\"\n");
    }
    if draw.chance(1, 2) {
        let app = APPS[draw.below(APPS.len())];
        text.push_str(&format!("app = {}\n", basic(app)));
    }
    if draw.chance(1, 2) {
        text.push_str(&format!(
            "sharing = {}\n",
            basic(if draw.flip() { "global" } else { "app" })
        ));
    }
    let listed = if fault == Some(1) {
        "[\"no-such-tenant\"]".to_owned()
    } else {
        tenants(draw, configured)
    };
    text.push_str(&format!("tenants = {listed}\n"));
    if fault == Some(0) {
        text.push_str("bogus = 1\n");
    }
    // A disabled entry is read as absent: a fault in it may go unseen.
    let enabled = fault.is_some() || !draw.chance(1, 6);
    if !enabled {
        text.push_str("enabled = false\n");
    }
    out.text.push_str(&text);
    out.entries.push(Written {
        name: name.clone(),
        args: args.clone(),
        enabled,
    });
    // A disabled entry is read as absent, so no later definition may call it.
    if enabled {
        scope.earlier.push((name, arity));
    }
}

/// A `splunk.toml`: `[platform]`, one to three `[[tenants]]`, then up to six
/// entries; one file in four with a `fault` in one of them.
pub fn file(draw: &mut Draw<'_, '_>) -> File {
    let mut out = File::default();
    let count = usize::try_from(draw.range(1, 3)).unwrap_or(1);
    out.tenants = TENANTS
        .iter()
        .take(count)
        .map(|(tenant, app)| ((*tenant).to_owned(), (*app).to_owned()))
        .collect();
    out.text
        .push_str("[platform]\nenabled = true\nname = \"Splunk Enterprise Security\"\n");
    for (tenant, app) in &out.tenants {
        out.text.push_str(&format!(
            "\n[[tenants]]\nname = \"{tenant}\"\nstrategies = [\"PREVIEW\", \"RELEASE\"]\n\
             [tenants.setup]\nurl = \"$SPLUNK_URL\"\nport = 8089\ntoken = \"$SPLUNK_TOKEN\"\n\
             app = \"{app}\"\n"
        ));
    }
    let configured = out.tenants.clone();
    let entries = draw.range(1, 6);
    let faulted = if draw.chance(1, 4) {
        Some(draw.range(0, entries - 1))
    } else {
        None
    };
    let mut scope = Scope {
        earlier: Vec::new(),
    };
    for at in 0..entries {
        let fault = if faulted == Some(at) {
            Some(u8::try_from(draw.range(0, 4)).unwrap_or(0))
        } else {
            None
        };
        let before = out.entries.len();
        entry(draw, &configured, &mut scope, &mut out, fault);
        // An entry not written (its name and arity taken) is no fault.
        out.fault |= fault.is_some() && out.entries.len() > before;
    }
    out
}

/// A search over `file`'s entries: calls to them (arguments right or wrong in
/// number), to the catalogue's names, to a name nobody defines, and a
/// malformed call, between SPL.
pub fn search(draw: &mut Draw<'_, '_>, file: &File) -> String {
    let mut out = String::from("index=main sourcetype=WinEventLog:Security");
    for _ in 0..draw.range(1, 4) {
        let call = if file.entries.is_empty() {
            "`get_user(user)`".to_owned()
        } else {
            let entry = &file.entries[draw.below(file.entries.len())];
            // One argument too few or too many, now and then.
            let arity = match draw.range(0, 7) {
                0 => entry.args.len() + 1,
                1 => entry.args.len().saturating_sub(1),
                _ => entry.args.len(),
            };
            let values: Vec<String> = (0..arity).map(|_| call_argument(draw, &[])).collect();
            if arity == 0 {
                format!("`{}`", entry.name)
            } else {
                format!("`{}({})`", entry.name, values.join(", "))
            }
        };
        let piece = choose!(*draw;
            6 => call,
            2 => "`security_content_ctime(_time)`".to_owned(),
            1 => "`no_such_macro`".to_owned(),
            1 => "`two words`".to_owned(),
            1 => "`unclosed".to_owned(),
            1 => "\"`quoted`\"".to_owned(),
            else 1 => "``` a comment ```".to_owned(),
        );
        out.push_str(if draw.flip() { " " } else { "\n| search " });
        out.push_str(&piece);
    }
    out
}

/// A tenant's snapshot: `meta.json` and `macros.json`, as `opentide sync
/// splunk` writes them, with stanzas the file's names and others, some
/// disabled or private.
pub fn snapshot(draw: &mut Draw<'_, '_>, tenant: &str) -> (String, String) {
    let meta = format!(
        "{{\n  \"taken\": \"2026-12-18T00:00:00Z\",\n  \"tenant\": \"{tenant}\",\n  \
         \"url\": \"https://splunk.example.com:8089\"\n}}\n"
    );
    let mut stanzas: Vec<String> = Vec::new();
    for _ in 0..draw.range(0, 4) {
        let name = NAMES[draw.below(NAMES.len())];
        let arity = draw.range(0, 2);
        let args: Vec<String> = ARGS
            .iter()
            .take(usize::try_from(arity).unwrap_or(0))
            .map(|a| format!("\"{a}\""))
            .collect();
        let stanza = if arity == 0 {
            name.to_owned()
        } else {
            format!("{name}({arity})")
        };
        let sharing = choose!(*draw;
            3 => "global",
            3 => "app",
            else 1 => "user",
        );
        let app = APPS[draw.below(APPS.len())];
        let call = NAMES[draw.below(NAMES.len())];
        stanzas.push(format!(
            "    {{\n      \"app\": \"{app}\",\n      \"args\": [{}],\n      \
             \"definition\": \"index=main `{call}`\",\n      \"description\": \"\",\n      \
             \"disabled\": {},\n      \"errormsg\": \"\",\n      \"iseval\": {},\n      \
             \"name\": \"{name}\",\n      \"owner\": \"nobody\",\n      \"removable\": true,\n      \
             \"sharing\": \"{sharing}\",\n      \"stanza\": \"{stanza}\",\n      \
             \"validation\": \"\"\n    }}",
            args.join(", "),
            draw.chance(1, 5),
            draw.chance(1, 6),
        ));
    }
    let macros = if stanzas.is_empty() {
        "{\n  \"macros\": []\n}\n".to_owned()
    } else {
        format!("{{\n  \"macros\": [\n{}\n  ]\n}}\n", stanzas.join(",\n"))
    };
    (meta, macros)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::generate::workspace::spread;
    use arbitrary::Unstructured;
    use opentide_core::splunk_macros::Tenant;
    use opentide_workspace::splunk_macros::parse;

    fn drawn(bytes: &[u8]) -> (File, String, (String, String)) {
        let mut u = Unstructured::new(bytes);
        let mut draw = Draw::new(&mut u);
        let file = file(&mut draw);
        let search = search(&mut draw, &file);
        let snapshot = snapshot(&mut draw, "splunk-prod");
        (file, search, snapshot)
    }

    fn tenants_of(file: &File) -> Vec<Tenant> {
        file.tenants
            .iter()
            .map(|(name, app)| Tenant {
                name: name.clone(),
                app: app.clone(),
            })
            .collect()
    }

    /// Every alternative of every `choose!` of this file is written
    /// (`generate::choose`).
    #[test]
    fn every_alternative_of_every_choice_is_written() {
        crate::generate::choose::census::assert_every_alternative(
            file!(),
            include_str!("splunk_macros.rs"),
            0xb5ea_6fbf_cdf9_869f,
            |written| {
                let mut inputs: Vec<Vec<u8>> = (0..600).map(spread).collect();
                inputs.extend((0..=255u8).map(|byte| vec![byte; 600]));
                for first in 0..32u8 {
                    for second in 0..=255u8 {
                        inputs.push([first, second].repeat(300));
                    }
                }
                for bytes in inputs {
                    written.add(&drawn(&bytes));
                }
            },
        );
    }

    /// A file drawn without a fault reads without an issue, with the entries
    /// it wrote; one with a fault has an issue.
    #[test]
    fn the_reader_gives_back_what_was_written() {
        let (mut clean, mut faulted, mut entries) = (0, 0, 0);
        for seed in 0..2_000 {
            let (drawn, _, _) = drawn(&spread(seed));
            let read = parse(&drawn.text, &tenants_of(&drawn));
            if drawn.fault {
                faulted += 1;
                assert!(!read.issues.is_empty(), "no issue in:\n{}", drawn.text);
                continue;
            }
            clean += 1;
            assert!(
                read.issues.is_empty(),
                "{:?} in:\n{}",
                read.issues,
                drawn.text
            );
            let mut want: Vec<Written> = drawn.entries.clone();
            let mut got: Vec<Written> = read
                .entries
                .iter()
                .map(|entry| Written {
                    name: entry.name.clone(),
                    args: entry.args.clone(),
                    enabled: entry.enabled,
                })
                .collect();
            want.sort();
            got.sort();
            assert_eq!(got, want, "in:\n{}", drawn.text);
            entries += want.len();
        }
        assert!(
            clean > 1_200 && faulted > 300,
            "{clean} clean, {faulted} faulted"
        );
        assert!(entries > 3_000, "{entries} entries");
    }
}
