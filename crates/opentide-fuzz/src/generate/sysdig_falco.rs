//! The Falco macros and lists of `platforms/sysdig.toml` (sysdig-falco-1.0
//! rev. 3, #3493, #3560): its `[[tenants]]`, then `[[lists]]` and
//! `[[macros]]` entries that name those tenants, read one another and the
//! snapshots' names (`generate::sysdig`), append to a base or define one, and
//! write their strings in each of TOML's four forms, escapes and line-ending
//! backslashes included.
//!
//! [`file()`] draws one. One file in four breaks one constraint the reader
//! checks (a fault: an unknown key, no tenants, an unknown tenant, a name
//! that is no Falco name, a macro with items, a duplicate, a kind clash, an
//! append that neither `and`s nor `or`s, a cycle, TOML that does not read);
//! the rest read without an issue, and [`File`] says which entries they hold.

use super::Draw;
use crate::choose;

/// The tenants the file configures (`[[tenants]]`); a fault names another.
pub const TENANTS: [&str; 3] = ["eu3", "us2", "lab"];

/// The names lists take; none is a macro's, so no two kinds clash. The first
/// three are lists a snapshot may hold (`generate::sysdig`): an append to
/// one has its base there.
const LIST_NAMES: [&str; 6] = [
    "shell_binaries",
    "allowed_debug_images",
    "ci_runners",
    "trusted_registries",
    "build_hosts",
    "allowed_ports",
];

/// The names macros take; the first three are macros a snapshot may hold.
const MACRO_NAMES: [&str; 6] = [
    "spawned_process",
    "container",
    "shell_procs",
    "user_known_ci",
    "in_build_container",
    "expected_writer",
];

/// One entry the file writes: what the reader must give back for it.
#[derive(Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct Written {
    /// `true` for a macro, `false` for a list.
    pub macro_: bool,
    /// Its name.
    pub name: String,
    /// Whether it appends.
    pub append: bool,
    /// Whether it is enabled.
    pub enabled: bool,
}

/// A drawn `sysdig.toml`.
#[derive(Clone, Debug, Default, PartialEq, Eq, Hash)]
pub struct File {
    /// The text.
    pub text: String,
    /// The tenants its `[[tenants]]` configure.
    pub tenants: Vec<String>,
    /// The entries, in the order written.
    pub entries: Vec<Written>,
    /// Whether one constraint is broken on purpose: then the reader has at
    /// least one issue; otherwise none, and gives back [`File::entries`].
    pub fault: bool,
}

/// What one entry reads: the earlier macros it may name, the lists; and the
/// macros some entry named, which no later entry defines again. Every name a
/// macro reads then has its last definition before the reader's, so no
/// macro reads itself through others: the file has no cycle unless a fault
/// writes one.
struct Scope {
    lists: Vec<String>,
    macros: Vec<String>,
    named: Vec<String>,
}

/// A string of TOML holding `value` (no `"`, `'`, `\` or line break in it):
/// basic, literal, or a basic one with an escape for each `.` or `_`.
fn string(draw: &mut Draw<'_, '_>, value: &str) -> String {
    choose!(*draw;
        4 => format!("\"{value}\""),
        2 => format!("'{value}'"),
        1 => format!("\"{}\"", value.replace('_', "\\u005F")),
        else 1 => format!("\"{}\"", value.replace('.', "\\u002e")),
    )
}

/// A condition's text in one of the four forms, its words joined by single
/// spaces (the reader joins a multi-line one's lines so).
fn condition_string(draw: &mut Draw<'_, '_>, words: &[String]) -> String {
    let one_line = words.join(" ");
    let (head, tail) = words.split_at(words.len() / 2);
    let (head, tail) = (head.join(" "), tail.join(" "));
    choose!(*draw;
        4 => format!("\"{}\"", one_line.replace('"', "\\\"")),
        2 => format!("'{one_line}'"),
        2 => format!("\"\"\"\n{head}\n{tail}\"\"\""),
        1 => format!("\"\"\"\n{head} \\\n    {tail}\"\"\""),
        1 => format!("'''\n{head}\n{tail}'''"),
        else 1 => format!("\"{}\"", one_line.replace('"', "\\\"").replace(' ', "\\t")),
    )
}

/// One term of a condition: a field test, a list read, an earlier macro.
fn term(draw: &mut Draw<'_, '_>, scope: &mut Scope, own: &str) -> String {
    let list = scope
        .lists
        .get(draw.below(scope.lists.len().max(1)))
        .cloned()
        .unwrap_or_else(|| "no_such_list".to_owned());
    let others: Vec<&String> = scope.macros.iter().filter(|name| *name != own).collect();
    let earlier = others
        .get(draw.below(others.len().max(1)))
        .map_or_else(|| "evt.type = open".to_owned(), |name| (*name).clone());
    if scope.macros.contains(&earlier) {
        scope.named.push(earlier.clone());
    }
    choose!(*draw;
        3 => "evt.type = execve".to_owned(),
        3 => format!("proc.name in ({list})"),
        2 => earlier,
        1 => "container.image.repository startswith \"registry.example.com/ci/\"".to_owned(),
        1 => "fd.name = /etc/shadow".to_owned(),
        1 => "proc.nmae = sh".to_owned(),
        else 1 => "not proc.pname in (sh, bash)".to_owned(),
    )
}

/// A condition of one to four terms; an append's starts with `and` or `or`.
fn condition(draw: &mut Draw<'_, '_>, scope: &mut Scope, own: &str, append: bool) -> Vec<String> {
    let mut words = Vec::new();
    if append {
        words.push(if draw.flip() { "and" } else { "or" }.to_owned());
    }
    for at in 0..draw.range(1, 4) {
        if at > 0 {
            words.push(if draw.flip() { "and" } else { "or" }.to_owned());
        }
        words.extend(term(draw, scope, own).split(' ').map(str::to_owned));
    }
    words
}

/// A list's items: one to four strings, some written with an escape.
fn items(draw: &mut Draw<'_, '_>) -> String {
    let all = ["sh", "bash", "gitlab-runner", "registry.example.com", "nu"];
    let count = usize::try_from(draw.range(1, 4)).unwrap_or(1);
    let written: Vec<String> = (0..count)
        .map(|_| {
            let item = draw.pick(&all);
            string(draw, item)
        })
        .collect();
    choose!(*draw;
        3 => format!("[{}]", written.join(", ")),
        1 => format!("[\n  {},\n]", written.join(",\n  ")),
        else 1 => format!("[{}, ]", written.join(",")),
    )
}

/// The `tenants` array of an entry: one or more of the configured ones.
fn tenants(draw: &mut Draw<'_, '_>, configured: &[String]) -> String {
    let first = draw.below(configured.len().max(1));
    let named: Vec<String> = configured
        .iter()
        .enumerate()
        .filter(|(at, _)| *at == first || draw.chance(1, 3))
        .map(|(_, tenant)| format!("\"{tenant}\""))
        .collect();
    format!("[{}]", named.join(", "))
}

/// The keys every entry may carry after its body: a description, `append`,
/// `enabled`, in a drawn order.
fn optional_keys(draw: &mut Draw<'_, '_>, append: bool, enabled: bool) -> String {
    let mut out = String::new();
    if draw.chance(1, 2) {
        out.push_str(&choose!(*draw;
            3 => "description = \"Owner: build platform.\"\n".to_owned(),
            1 => "description = '''\nTwo lines,\nreviewed every quarter.'''\n".to_owned(),
            else 1 => "description = \"Ticket \\\"SEC-1234\\\" \\u00e9t\\u00e9\"\n".to_owned(),
        ));
    }
    if append || draw.chance(1, 4) {
        out.push_str(&format!("append = {append}\n"));
    }
    if !enabled || draw.chance(1, 4) {
        out.push_str(&format!("enabled = {enabled}\n"));
    }
    out
}

/// One entry: a list or a macro, a base or an append, on some tenants.
fn entry(draw: &mut Draw<'_, '_>, configured: &[String], scope: &mut Scope, out: &mut File) {
    let macro_ = draw.chance(1, 2);
    let pool: &[&str] = if macro_ { &MACRO_NAMES } else { &LIST_NAMES };
    let name = (*draw.pick_ref(pool)).to_owned();
    let append = draw.chance(1, 3);
    let enabled = !draw.chance(1, 8);
    let key = Written {
        macro_,
        name: name.clone(),
        append,
        enabled,
    };
    // Two enabled entries with one key on one tenant are a duplicate: draw
    // again rather than write a fault that was not chosen.
    // A macro some entry named is not defined again: that could close a
    // cycle ([`Scope`]).
    if out
        .entries
        .iter()
        .any(|held| held.macro_ == macro_ && held.name == name && held.append == append)
        || (macro_ && scope.named.contains(&name))
    {
        return;
    }
    let header = if macro_ { "[[macros]]" } else { "[[lists]]" };
    let body = if macro_ {
        let words = condition(draw, scope, &name, append);
        format!("condition = {}\n", condition_string(draw, &words))
    } else {
        format!("items = {}\n", items(draw))
    };
    let named = string(draw, &name);
    let on = tenants(draw, configured);
    let rest = optional_keys(draw, append, enabled);
    out.text.push_str(&format!(
        "\n{header}\nname = {named}\ntenants = {on}\n{body}{rest}"
    ));
    if macro_ {
        scope.macros.push(name);
    } else {
        scope.lists.push(name);
    }
    out.entries.push(key);
}

/// The fault a file breaks on purpose, written at its end.
fn fault(draw: &mut Draw<'_, '_>) -> String {
    choose!(*draw;
        1 => "[[lists]]\nname = \"extra\"\ntenants = [\"eu3\"]\nitems = [\"sh\"]\ncolour = \"red\"\n".to_owned(),
        1 => "[[lists]]\nname = \"empty_on\"\ntenants = []\nitems = [\"sh\"]\n".to_owned(),
        1 => "[[lists]]\nname = \"nowhere\"\nitems = [\"sh\"]\n".to_owned(),
        1 => "[[lists]]\nname = \"elsewhere\"\ntenants = [\"mars\"]\nitems = [\"sh\"]\n".to_owned(),
        1 => "[[macros]]\nname = \"and\"\ntenants = [\"eu3\"]\ncondition = \"evt.type = open\"\n".to_owned(),
        1 => "[[lists]]\nname = \"9lives\"\ntenants = [\"eu3\"]\nitems = [\"sh\"]\n".to_owned(),
        1 => "[[macros]]\nname = \"with_items\"\ntenants = [\"eu3\"]\nitems = [\"sh\"]\n".to_owned(),
        1 => "[[lists]]\nname = \"twice\"\ntenants = [\"eu3\"]\nitems = [\"a\"]\n\n[[lists]]\nname = \"twice\"\ntenants = [\"eu3\"]\nitems = [\"b\"]\n".to_owned(),
        1 => "[[lists]]\nname = \"clash\"\ntenants = [\"eu3\"]\nitems = [\"sh\"]\n\n[[macros]]\nname = \"clash\"\ntenants = [\"eu3\"]\ncondition = \"evt.type = open\"\n".to_owned(),
        1 => "[[macros]]\nname = \"bare_append\"\ntenants = [\"eu3\"]\ncondition = \"proc.pname = make\"\nappend = true\n".to_owned(),
        1 => "[[macros]]\nname = \"loop_a\"\ntenants = [\"eu3\"]\ncondition = \"loop_b\"\n\n[[macros]]\nname = \"loop_b\"\ntenants = [\"eu3\"]\ncondition = \"loop_a and evt.type = open\"\n".to_owned(),
        1 => "[[lists]]\nname = 5\ntenants = [\"eu3\"]\nitems = [\"sh\"]\n".to_owned(),
        1 => "[[macros]]\nname = \"empty_append\"\ntenants = [\"eu3\"]\ncondition = \"\"\nappend = true\n".to_owned(),
        else 1 => "[[lists]]\nname = \"unclosed\ntenants = [\"eu3\"]\n".to_owned(),
    )
}

/// A `sysdig.toml`: `[platform]`, one to three `[[tenants]]`, then up to six
/// entries; one file in four with a `fault` at its end.
pub fn file(draw: &mut Draw<'_, '_>) -> File {
    let mut out = File::default();
    let count = draw.range(1, 3);
    out.tenants = TENANTS
        .iter()
        .take(usize::try_from(count).unwrap_or(1))
        .map(|tenant| (*tenant).to_owned())
        .collect();
    out.text
        .push_str("[platform]\nenabled = true\nname = \"Sysdig Secure\"\n");
    for tenant in &out.tenants {
        out.text.push_str(&format!(
            "\n[[tenants]]\nname = \"{tenant}\"\nstrategies = [\"PREVIEW\", \"RELEASE\"]\n\
             [tenants.setup]\nurl = \"https://{tenant}.sysdig.invalid\"\n\
             api_token = \"$SYSDIG_SECURE_API_TOKEN\"\n"
        ));
    }
    let configured = out.tenants.clone();
    let mut scope = Scope {
        lists: Vec::new(),
        macros: Vec::new(),
        named: Vec::new(),
    };
    for _ in 0..draw.below(7) {
        entry(draw, &configured, &mut scope, &mut out);
    }
    if draw.chance(1, 4) {
        let broken = fault(draw);
        out.text.push('\n');
        out.text.push_str(&broken);
        out.fault = true;
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::generate::workspace::spread;
    use arbitrary::Unstructured;
    use opentide_workspace::sysdig_falco::{Kind, parse};

    fn drawn(bytes: &[u8]) -> File {
        let mut u = Unstructured::new(bytes);
        file(&mut Draw::new(&mut u))
    }

    /// Every alternative of every `choose!` of this file is written
    /// (`generate::choose`).
    #[test]
    fn every_alternative_of_every_choice_is_written() {
        crate::generate::choose::census::assert_every_alternative(
            file!(),
            include_str!("sysdig_falco.rs"),
            0x894d_d4fc_11e5_78f6,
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
            let drawn = drawn(&spread(seed));
            let read = parse(&drawn.text, &drawn.tenants);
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
            let mut want: Vec<_> = drawn.entries.clone();
            let mut got: Vec<Written> = read
                .entries
                .iter()
                .map(|entry| Written {
                    macro_: entry.kind() == Kind::Macro,
                    name: entry.name.clone(),
                    append: entry.append,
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
