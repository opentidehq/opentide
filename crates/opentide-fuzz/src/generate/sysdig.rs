//! A Sysdig tenant snapshot and the rules that name what it holds (#3452,
//! #3453, #3493): the files `opentide sync sysdig` writes under
//! `.opentide/catalogs/sysdig/<tenant>/`, and Sysdig rules whose `policies`,
//! `tenants`, macros, lists and `append_to_rule` name the snapshot's own
//! policies, macros, lists and rules, or something it lacks.
//!
//! [`snapshot`] draws the files, [`rule`] a rule file over them. A workspace
//! with both reaches the checks that read the snapshots: the policy
//! diagnostics, hover and completion of the editor, and the names a Falco
//! condition resolves against the tenants.

use serde_json::{Value, json};

use super::Draw;
use crate::choose;

/// The tenants a snapshot may hold.
const TENANTS: [&str; 3] = ["eu3", "us2", "lab"];

/// The policy types a tenant holds: `falco` takes `syscall` rules, the rest
/// the other sources.
const TYPES: [&str; 3] = ["falco", "awscloudtrail", "k8s_audit"];

/// The names of the macros and lists a snapshot may define.
const MACROS: [&str; 3] = ["spawned_process", "container", "shell_procs"];
const LISTS: [&str; 3] = ["shell_binaries", "allowed_debug_images", "ci_runners"];

/// The rules a snapshot may hold, which a tuning appends to.
const RULES: [&str; 2] = ["Terminal shell in container", "Write below etc"];

/// What a snapshot holds, for a rule to name.
#[derive(Debug, Clone, Default)]
pub struct Names {
    /// The tenants that have a snapshot.
    pub tenants: Vec<String>,
    /// The ids of the policies they hold.
    pub policies: Vec<i64>,
}

/// A snapshot's files, as paths from the workspace's root and their text.
pub type Files = Vec<(String, String)>;

fn put(files: &mut Files, tenant: &str, file: &str, value: &Value) {
    let mut text = serde_json::to_string_pretty(value).unwrap_or_default();
    text.push('\n');
    files.push((format!(".opentide/catalogs/sysdig/{tenant}/{file}"), text));
}

/// The snapshots of up to three tenants, and what they hold. One file in
/// twelve is broken: not JSON, the wrong shape or missing, and a tenant
/// may have no `meta.json` (then it has no snapshot).
pub fn snapshot(draw: &mut Draw<'_, '_>) -> (Files, Names) {
    let mut files = Files::new();
    let mut names = Names::default();
    for tenant in TENANTS.iter().take(draw.below(4)) {
        names.tenants.push((*tenant).to_owned());
        let policies: Vec<Value> = (1..=draw.range(1, 5))
            .map(|id| {
                let kind = if id == 1 { "falco" } else { draw.pick(&TYPES) };
                json!({
                    "enabled": !draw.chance(1, 4),
                    "id": 100 + id,
                    "managed": draw.chance(1, 5),
                    "name": format!("Policy {id}"),
                    "type": kind,
                })
            })
            .collect();
        names
            .policies
            .extend(policies.iter().filter_map(|policy| policy["id"].as_i64()));
        let rules: Vec<Value> = RULES
            .iter()
            .take(draw.below(3))
            .enumerate()
            .map(|(at, name)| {
                let id = 1000 + i64::try_from(at).unwrap_or(0);
                let tuning = draw.chance(1, 3);
                json!({
                    "ids": [id, id + 50],
                    "name": name,
                    "source": if draw.flip() { "syscall" } else { "k8s_audit" },
                    "tunings": if tuning { json!([id + 50]) } else { json!([]) },
                })
            })
            .collect();
        let macros: Vec<Value> = MACROS
            .iter()
            .take(draw.below(4))
            .map(|name| json!({ "condition": "evt.type = execve", "name": name }))
            .collect();
        let lists: Vec<Value> = LISTS
            .iter()
            .take(draw.below(4))
            .map(|name| json!({ "items": ["sh", "bash"], "name": name }))
            .collect();
        let url = choose!(*draw;
            4 => format!("https://{tenant}.app.sysdig.com"),
            1 => format!("https://user:pass@{tenant}.app.sysdig.com/?q=1#x"),
            else 1 => "ftp://elsewhere".to_owned(),
        );
        put(
            &mut files,
            tenant,
            "meta.json",
            &json!({ "taken": "2026-12-01T00:00:00Z", "tenant": tenant, "url": url }),
        );
        for (file, value) in [
            ("policies.json", Value::Array(policies)),
            ("rules.json", Value::Array(rules)),
            ("macros.json", Value::Array(macros)),
            ("lists.json", Value::Array(lists)),
        ] {
            if draw.chance(1, 12) {
                broken(draw, &mut files, tenant, file, &value);
            } else {
                put(&mut files, tenant, file, &value);
            }
        }
    }
    (files, names)
}

/// `file` of `tenant` written wrong: cut short, the wrong type, an object
/// of the wrong shape, or left out.
fn broken(draw: &mut Draw<'_, '_>, files: &mut Files, tenant: &str, file: &str, value: &Value) {
    let path = format!(".opentide/catalogs/sysdig/{tenant}/{file}");
    let text = choose!(*draw;
        1 => value.to_string().chars().take(9).collect::<String>(),
        1 => "{}".to_owned(),
        1 => "[1, 2]".to_owned(),
        else 1 => return,
    );
    files.push((path, text));
}

/// A Sysdig rule file named `name` with the UUID `uuid`, over `names`: a rule
/// that lists policies of the snapshots, or does not, with a condition that
/// names macros and lists the snapshot defines, or not, or a tuning of one of
/// the rules a snapshot holds.
pub fn rule(draw: &mut Draw<'_, '_>, names: &Names, uuid: &str) -> String {
    let tenants = if names.tenants.is_empty() || draw.chance(1, 2) {
        String::new()
    } else {
        let tenant = draw.pick_ref(&names.tenants);
        format!("    tenants: [{tenant}]\n")
    };
    let policies = if names.policies.is_empty() || draw.chance(1, 6) {
        format!("    policies: [{}]\n", draw.range(1, 999))
    } else {
        let first = *draw.pick_ref(&names.policies);
        let second = *draw.pick_ref(&names.policies);
        choose!(*draw;
            3 => format!("    policies: [{first}]\n"),
            2 => format!("    policies:\n      - {first}  # Policy\n      - {second}\n"),
            1 => format!("    policies:\n      - {first}\n      - \n"),
            else 1 => "    policies: [\n".to_owned(),
        )
    };
    let source = choose!(*draw;
        4 => "    source: syscall\n",
        1 => "    source: awscloudtrail\n",
        1 => "    source: nope\n",
        else 1 => "",
    );
    let macro_name = if draw.flip() {
        *draw.pick_ref(&MACROS)
    } else {
        "no_such_macro"
    };
    let list_name = if draw.flip() {
        *draw.pick_ref(&LISTS)
    } else {
        "no_such_list"
    };
    let body = if draw.chance(1, 4) {
        let target = if draw.flip() {
            *draw.pick_ref(&RULES)
        } else {
            "No such rule"
        };
        format!(
            "    append_to_rule: {target}\n    condition: and not proc.pname in ({list_name})\n"
        )
    } else {
        format!(
            "{source}    condition: >\n      {macro_name} and proc.name in ({list_name})\n    \
             output: >\n      shell user=%user.name\n"
        )
    };
    format!(
        "name: Sysdig {name}\nmetadata:\n  uuid: {uuid}\n  schema: rule::1.0\n  version: 1\n  \
         created: '2026-11-02'\n  modified: '2026-11-02'\n  tlp: clear\n  author: Detection \
         Engineering\ndescription: |\n  A shell.\nresponse:\n  alert_severity: Low\n\
         configurations:\n  sysdig:\n    enabled: true\n    schema: platform::sysdig::1.1\n    \
         status: STAGING\n{tenants}{policies}{body}",
        name = draw.slug(),
    )
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::generate::workspace::spread;
    use arbitrary::Unstructured;

    fn drawn(bytes: &[u8]) -> (Files, Names, String) {
        let mut u = Unstructured::new(bytes);
        let mut draw = Draw::new(&mut u);
        let (files, names) = snapshot(&mut draw);
        let text = rule(&mut draw, &names, "00000000-0000-4000-8000-000000000001");
        (files, names, text)
    }

    /// Every alternative of every `choose!` of this file is written
    /// (`generate::choose`).
    #[test]
    fn every_alternative_of_every_choice_is_written() {
        crate::generate::choose::census::assert_every_alternative(
            file!(),
            include_str!("sysdig.rs"),
            0x411d_0d12_9b5c_1b0a,
            |written| {
                let mut inputs: Vec<Vec<u8>> = (0..400).map(spread).collect();
                // Buffers of one repeated byte take the same alternative again
                // and again: the rare ones (a file written wrong) among them.
                inputs.extend((0..=255u8).map(|byte| vec![byte; 600]));
                // Two bytes taking turns: a rare choice (one draw in twelve
                // broken) then meets each of its alternatives.
                for first in 0..24u8 {
                    for second in 0..=255u8 {
                        inputs.push([first, second].repeat(300));
                    }
                }
                for bytes in inputs {
                    let (files, names, rule) = drawn(&bytes);
                    written.add(&files);
                    written.add(&names);
                    written.add(&rule);
                }
            },
        );
    }

    #[test]
    fn a_drawn_snapshot_is_read_by_the_workspace() {
        use opentide_workspace::MemoryFs;
        use opentide_workspace::catalogs::sysdig as catalog;
        let mut read = 0;
        for seed in 0..200 {
            let (files, names, _) = drawn(&spread(seed));
            let fs = MemoryFs::new();
            for (path, text) in &files {
                fs.write(std::path::Path::new("/ws").join(path), text.as_str());
            }
            for tenant in catalog::tenants(&fs, std::path::Path::new("/ws")) {
                assert!(names.tenants.contains(&tenant));
                if let Ok(Some(policies)) =
                    catalog::policies(&fs, std::path::Path::new("/ws"), &tenant)
                {
                    assert!(!policies.is_empty());
                    read += 1;
                }
            }
        }
        assert!(read > 0);
    }

    #[test]
    fn no_bytes_draw_no_snapshot() {
        let (files, names, _) = drawn(&[]);
        assert!(files.is_empty() && names.tenants.is_empty());
    }

    #[test]
    fn the_spread_draws_tenants_with_the_five_files_and_a_rule_that_names_policies() {
        let mut whole = false;
        let mut policies = false;
        for seed in 0..100 {
            let (files, names, rule) = drawn(&spread(seed));
            whole |= names.tenants.iter().any(|tenant| {
                ["meta", "policies", "rules", "macros", "lists"]
                    .iter()
                    .all(|file| {
                        files.iter().any(|(path, _)| {
                            path == &format!(".opentide/catalogs/sysdig/{tenant}/{file}.json")
                        })
                    })
            });
            policies |= rule.contains("policies:") && rule.contains("platform::sysdig::1.1");
        }
        assert!(whole && policies);
    }
}
