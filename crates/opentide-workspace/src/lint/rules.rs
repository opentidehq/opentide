//! The `rules` check's lints that read one object file (RFC 0048, "Rule
//! hygiene, triage and tests"): `technique_removed` and
//! `false_positives_empty`. What each reports, and its examples, are its page
//! in specifications, `lints/pages/`.
//!
//! The offsets come from `Document::span` and the edits go in through
//! [`crate::fix`], both proved.
//!
//! Verus: pending #5382

use std::collections::BTreeSet;

use opentide_schema::node::{Document, Span};
use opentide_schema::objects::FieldRole;
use opentide_schema::tree::{Node, Value};
use opentide_schema::vocab::sentinel::SentinelAttack;
use opentide_schema::vocab::{Vocabulary, bundled};

use super::{Draft, Record, codes};
use crate::diagnostic::{Fix, TextEdit};
use crate::fields::{role_nodes, schema_id};

/// The findings on `record`, parsed to `document`.
// unproved(pending #5382)
pub(super) fn findings(record: &Record, document: &Document) -> Vec<Draft> {
    let Some(root) = document.root_node() else {
        return Vec::new();
    };
    let mut found = removed_techniques(record, document, root);
    found.extend(no_false_positives(record, document, root));
    found
}

/// One finding for each technique of the object that ATT&CK removed. A
/// platform's own technique fields follow the release that platform reads, so
/// they are not looked at.
// unproved(pending #5382)
fn removed_techniques(record: &Record, document: &Document, root: Node<'_>) -> Vec<Draft> {
    let Some(vocabulary) = bundled::get("att&ck") else {
        return Vec::new();
    };
    let mut found = Vec::new();
    for (path, field) in role_nodes(root, FieldRole::Techniques) {
        let items: Vec<(Vec<String>, &str)> = match field.value() {
            Value::Str(text) => vec![(path, text.trim())],
            Value::Seq(items) => items
                .iter()
                .enumerate()
                .filter_map(|(index, item)| {
                    let mut at = path.clone();
                    at.push(index.to_string());
                    Some((at, item.as_str()?.trim()))
                })
                .collect(),
            _ => continue,
        };
        let listed: BTreeSet<&str> = items.iter().map(|(_, id)| *id).collect();
        // What `--fix` writes over the items before this one.
        let mut written: BTreeSet<&str> = BTreeSet::new();
        for (at, id) in items {
            let Some(advice) = Advice::on(&vocabulary, id, (&listed, &written)) else {
                continue;
            };
            let span = document.span(&at, false);
            let mut draft = placed(
                record,
                codes::TECHNIQUE_REMOVED,
                advice.message,
                at,
                span.as_ref(),
            );
            draft.help = Some(advice.help);
            if let Some(new) = advice.replacement {
                written.insert(new);
                // Only the id as it is written: not one in a folded scalar.
                draft.fix = span.filter(|span| span.found && span.text == id).map(|at| {
                    let edit = TextEdit::new(at.line, at.column, at.end_line, at.end_column, new);
                    Fix::new(true, vec![edit])
                });
            }
            found.push(draft);
        }
    }
    found
}

/// The ids that took the place of the ATT&CK technique `id`, each with its
/// name: none when ATT&CK named none.
// unproved(pending #5382)
fn successors(id: &str) -> Vec<(&'static str, &'static str)> {
    let newer = &SentinelAttack::bundled().later.techniques;
    newer
        .iter()
        .filter(|(_, new)| new.replaces.iter().any(|old| old == id))
        .map(|(new, entry)| (new.as_str(), entry.name.as_str()))
        .collect()
}

/// Whether ATT&CK gives `new`, and nothing else, for the removed technique
/// `old`: what `lint --fix` may write over it.
// unproved(pending #5382)
pub(crate) fn is_only_successor(old: &str, new: &str) -> bool {
    matches!(successors(old).as_slice(), [(only, _)] if *only == new)
}

/// The ids a field names, and those the fixes before this one write there.
type Named<'a> = (&'a BTreeSet<&'a str>, &'a BTreeSet<&'a str>);

/// What to say of one removed technique.
#[derive(Debug, PartialEq, Eq)]
struct Advice {
    message: String,
    help: String,
    /// The id to write over it, when there is one and the field does not have
    /// it yet.
    replacement: Option<&'static str>,
}

impl Advice {
    /// The advice on `id` in a field that names `listed`, and in which `written`
    /// replace the removed ids before this one; `None` for an id
    /// that is current, or that the vocabulary does not hold (`validate`
    /// reports it).
    // unproved(pending #5382)
    fn on(vocabulary: &Vocabulary, id: &str, field: Named<'_>) -> Option<Self> {
        let entry = vocabulary.entries.get(id)?;
        entry.removed?;
        Some(Self::of(id, &entry.name, &successors(id), field))
    }

    // unproved(pending #5382)
    fn of(
        id: &str,
        name: &str,
        successors: &[(&'static str, &'static str)],
        (listed, written): Named<'_>,
    ) -> Self {
        let shown: Vec<String> = successors
            .iter()
            .map(|(new, name)| format!("{new} ({name})"))
            .collect();
        let shown = shown.join(" or ");
        let message = if successors.is_empty() {
            format!("ATT&CK removed {id} ({name}) and names no replacement")
        } else {
            format!("ATT&CK removed {id} ({name}): use {shown}")
        };
        let (help, replacement) = match successors {
            [] => (
                "name the technique that describes the behaviour now, or delete it".to_owned(),
                None,
            ),
            [(new, _)] if listed.contains(new) => {
                (format!("delete it: {new} is listed already"), None)
            }
            [(new, _)] if written.contains(new) => (
                format!("delete it if you write {new} for the one before it: it replaces both"),
                None,
            ),
            [(new, _)] => (format!("replace it with {new}"), Some(*new)),
            _ => (
                "write the one that describes the behaviour".to_owned(),
                None,
            ),
        };
        Self {
            message,
            help,
            replacement,
        }
    }
}

/// The fields of a rule 1.x that say what else sets it off: each platform's
/// block, and the list in it.
const FALSE_POSITIVES: [&[&str]; 2] = [
    &["configurations", "elastic", "false_positives"],
    &["configurations", "harfanglab", "sigma", "false_positives"],
];

/// Texts that fill the field and say nothing, in lower case, without a full
/// stop.
const SAYS_NOTHING: [&str; 9] = [
    "unknown",
    "none",
    "none known",
    "unlikely",
    "n/a",
    "na",
    "tbd",
    "todo",
    "-",
];

/// One finding for a rule with a field for its false alarms and no cause in
/// any: at the first field it wrote, else at the block that lacks it. A rule
/// whose platforms have no such field has nowhere to write one.
// unproved(pending #5382)
fn no_false_positives(record: &Record, document: &Document, root: Node<'_>) -> Option<Draft> {
    if !schema_id(root)?.starts_with("rule::") {
        return None;
    }
    let mut written: Option<Vec<String>> = None;
    let mut lacking: Option<Vec<String>> = None;
    for path in FALSE_POSITIVES {
        let (key, block) = path.split_last()?;
        let block_path = || block.iter().map(|part| (*part).to_owned()).collect();
        let Some(holder) = block.iter().try_fold(root, |node, part| node.get(part)) else {
            continue;
        };
        if !matches!(holder.value(), Value::Map(_)) {
            continue;
        }
        let Some(field) = holder.get(key) else {
            lacking = lacking.or_else(|| Some(block_path()));
            continue;
        };
        if names_a_cause(field) {
            return None;
        }
        written = written.or_else(|| {
            let mut at: Vec<String> = block_path();
            at.push((*key).to_owned());
            Some(at)
        });
    }
    let at = written.or(lacking)?;
    let span = document.span(&at, true);
    let mut draft = placed(
        record,
        codes::FALSE_POSITIVES_EMPTY,
        "The rule names no harmless cause of its alerts: whoever gets one starts from nothing"
            .to_owned(),
        at,
        span.as_ref(),
    );
    draft.help =
        Some("name one harmless cause in `false_positives`, and how to recognise it".to_owned());
    Some(draft)
}

/// Whether one text of `field` says something.
// unproved(pending #5382)
fn names_a_cause(field: Node<'_>) -> bool {
    match field.value() {
        Value::Str(text) => {
            let said = text.trim().trim_end_matches('.').trim_end().to_lowercase();
            !said.is_empty() && !SAYS_NOTHING.contains(&said.as_str())
        }
        Value::Seq(items) => items.iter().any(names_a_cause),
        _ => false,
    }
}

/// A finding on the field at `at`, which `span` places.
// unproved(no-decision): the parts of a finding, each put in its field
fn placed(
    record: &Record,
    code: &'static str,
    message: String,
    at: Vec<String>,
    span: Option<&Span>,
) -> Draft {
    let line = span.map(|span| span.line);
    let mut draft = Draft::new(record, message, code, None, line.map(|line| line - 1));
    draft.field_path = at;
    draft.line = line;
    draft.column = span.map(|span| span.column);
    draft.end_column = span.map(|span| span.end_column);
    draft
}

#[cfg(test)]
mod tests {
    use super::*;
    use opentide_schema::node;

    fn found(text: &str) -> Vec<Draft> {
        findings(&Record::default(), &node::load(text).unwrap())
    }

    fn techniques(items: &str) -> Vec<Draft> {
        found(&format!(
            "metadata: {{schema: threat::1.0}}\nthreat:\n  mitre_attack: {items}\n"
        ))
    }

    /// The replacement each finding's fix writes.
    fn fixes(found: &[Draft]) -> Vec<Option<&str>> {
        found
            .iter()
            .map(|draft| {
                let fix = draft.fix.as_ref()?;
                assert!(fix.safe);
                assert_eq!(fix.edits.len(), 1);
                Some(fix.edits[0].replacement.as_str())
            })
            .collect()
    }

    #[test]
    fn the_pages_technique_examples_find_and_accept() {
        let found = techniques("\n    - T1562.001");
        assert_eq!(found.len(), 1);
        assert_eq!(found[0].code, "technique_removed");
        assert_eq!(found[0].field_path, ["threat", "mitre_attack", "0"]);
        assert_eq!(
            found[0].message,
            "ATT&CK removed T1562.001 (Impair Defenses: Disable or Modify Tools): use T1685 (Disable or Modify Tools)"
        );
        assert_eq!(found[0].help.as_deref(), Some("replace it with T1685"));
        assert_eq!(
            found[0].fix,
            Some(Fix::new(true, vec![TextEdit::new(4, 7, 4, 16, "T1685")]))
        );
        assert_eq!(
            (found[0].yaml_line, found[0].line),
            (Some(3), Some(4)),
            "the item's own line"
        );
        assert_eq!((found[0].column, found[0].end_column), (Some(7), Some(16)));
        assert!(techniques("\n    - T1685").is_empty());
    }

    #[test]
    fn a_technique_is_read_in_each_kind_of_object_and_each_spelling() {
        for text in [
            "metadata: {schema: rule::1.1}\ntechniques: [T1562.001]\n",
            "metadata: {schema: rule::1.1}\ntechniques: T1562.001\n",
            "metadata: {schema: rule::1.1}\ntechniques: ['T1562.001']\n",
            "metadata: {schema: objective::1.1}\nobjective: {mitre_attack: [\"T1562.001\"]}\n",
        ] {
            assert_eq!(fixes(&found(text)), [Some("T1685")], "{text}");
        }
        // A quoted id with a space in it is reported, and left to the author.
        assert_eq!(fixes(&techniques("[' T1562.001']")), [None]);
        // The rest is validate's, or a platform's own.
        for text in [
            "metadata: {schema: rule::1.1}\ntechniques: [T1086, 5, ~]\n",
            "metadata: {schema: rule::1.1}\ntechniques: {a: T1562.001}\n",
            "metadata: {schema: rule::1.1}\nconfigurations: {sentinel: {alert: {techniques: [T1562.001]}}}\n",
        ] {
            assert!(found(text).is_empty(), "{text}");
        }
    }

    #[test]
    fn a_replacement_is_never_listed_twice() {
        let listed = techniques("[T1685, T1562.001]");
        assert_eq!(fixes(&listed), [None]);
        assert_eq!(
            listed[0].help.as_deref(),
            Some("delete it: T1685 is listed already")
        );
        // Two that became one: the first is replaced.
        assert_eq!(
            fixes(&techniques("[T1562, T1562.001]")),
            [Some("T1685"), None]
        );
        // The file does not name T1685 yet, and may never do: the advice on the
        // second holds either way.
        assert_eq!(
            techniques("[T1562, T1562.001]")[1].help.as_deref(),
            Some("delete it if you write T1685 for the one before it: it replaces both")
        );
        // Another field's list is its own.
        assert_eq!(
            fixes(&techniques("[T1562.001, T1562.002]")),
            [Some("T1685"), Some("T1685.001")]
        );
    }

    #[test]
    fn advice_depends_on_how_many_replacements_there_are() {
        let none = BTreeSet::new();
        let gone = Advice::of("T1", "Old", &[], (&none, &none));
        assert_eq!(
            gone,
            Advice {
                message: "ATT&CK removed T1 (Old) and names no replacement".to_owned(),
                help: "name the technique that describes the behaviour now, or delete it"
                    .to_owned(),
                replacement: None,
            }
        );
        let split = Advice::of(
            "T1",
            "Old",
            &[("T2", "Two"), ("T3", "Three")],
            (&none, &none),
        );
        assert_eq!(
            split,
            Advice {
                message: "ATT&CK removed T1 (Old): use T2 (Two) or T3 (Three)".to_owned(),
                help: "write the one that describes the behaviour".to_owned(),
                replacement: None,
            }
        );
    }

    /// Every id the vocabulary removed has the replacement ATT&CK gives, and
    /// each is a technique of today: the two lists follow one release.
    #[test]
    fn every_removed_technique_has_a_current_replacement_but_two() {
        let vocabulary = bundled::get("att&ck").unwrap();
        let removed: Vec<&str> = vocabulary
            .entries
            .values()
            .filter(|entry| entry.removed.is_some())
            .map(|entry| entry.key.as_str())
            .collect();
        assert!(removed.len() >= 27, "{removed:?}");
        let mut without = Vec::new();
        for id in removed {
            match successors(id).as_slice() {
                [] => without.push(id),
                [(new, _)] => {
                    assert_eq!(vocabulary.entries[*new].removed, None, "{id} -> {new}");
                    assert!(is_only_successor(id, new));
                }
                many => panic!("{id} became {many:?}: is the advice still right?"),
            }
        }
        without.sort_unstable();
        // Deprecated, not replaced.
        assert_eq!(without, ["T0807", "T0853"]);
        assert!(!is_only_successor("T1562.001", "T1686"));
        assert!(!is_only_successor("T0807", "T1059"));
    }

    fn elastic(field: &str) -> Vec<Draft> {
        found(&format!(
            "metadata: {{schema: rule::1.1}}\nconfigurations:\n  elastic:\n    query: x\n{field}"
        ))
    }

    fn sigma(field: &str) -> Vec<Draft> {
        found(&format!(
            "metadata: {{schema: rule::1.1}}\nconfigurations:\n  harfanglab:\n    sigma:\n      level: high\n{field}"
        ))
    }

    #[test]
    fn the_pages_false_alarm_examples_find_and_accept() {
        let empty = sigma("      false_positives:\n        - Unknown\n");
        assert_eq!(empty.len(), 1);
        assert_eq!(empty[0].code, "false_positives_empty");
        assert_eq!(
            empty[0].field_path,
            ["configurations", "harfanglab", "sigma", "false_positives"]
        );
        // The key, not the list under it.
        assert_eq!(
            (empty[0].line, empty[0].column, empty[0].end_column),
            (Some(6), Some(7), Some(22))
        );
        assert_eq!(
            empty[0].message,
            "The rule names no harmless cause of its alerts: whoever gets one starts from nothing"
        );
        assert_eq!(
            empty[0].help.as_deref(),
            Some("name one harmless cause in `false_positives`, and how to recognise it")
        );
        assert!(
            sigma(
                "      false_positives:\n        - Backup agents that read the registry hive each night, started by svc_backup\n"
            )
            .is_empty()
        );
    }

    #[test]
    fn a_field_that_says_nothing_is_empty() {
        for value in [
            "[]",
            "",
            "['']",
            "['  ', .]",
            "[none]",
            "[None known.]",
            "[Unlikely]",
            "[N/A]",
            "[na]",
            "[TBD]",
            "[ToDo]",
            "['-']",
            "[unknown, none]",
            "Unknown.",
            "[~]",
        ] {
            let text = format!("    false_positives: {value}\n");
            assert_eq!(elastic(&text).len(), 1, "{value}");
        }
        for value in [
            "[Backup agents]",
            "[unknown, Backup agents]",
            "Backup agents",
            "[unknown admin tools]",
        ] {
            let text = format!("    false_positives: {value}\n");
            assert!(elastic(&text).is_empty(), "{value}");
        }
    }

    #[test]
    fn a_missing_field_is_reported_at_its_block() {
        let absent = elastic("");
        assert_eq!(absent.len(), 1);
        assert_eq!(absent[0].field_path, ["configurations", "elastic"]);
        assert_eq!(
            (absent[0].line, absent[0].column, absent[0].end_column),
            (Some(3), Some(3), Some(10))
        );
    }

    #[test]
    fn a_rule_is_asked_once_and_only_where_it_can_answer() {
        let both = |elastic: &str, sigma: &str| {
            found(&format!(
                "metadata: {{schema: rule::1.1}}\nconfigurations:\n  elastic: {elastic}\n  harfanglab: {{sigma: {sigma}}}\n"
            ))
        };
        // The field someone wrote, before a block without one.
        let found_at = both("{query: x}", "{false_positives: [none]}");
        assert_eq!(found_at.len(), 1);
        assert_eq!(found_at[0].field_path.len(), 4);
        // The first of two.
        let first = both("{query: x}", "{level: high}");
        assert_eq!(first[0].field_path, ["configurations", "elastic"]);
        let first = both("{false_positives: []}", "{false_positives: []}");
        assert_eq!(first[0].field_path[1], "elastic");
        // One cause, on either platform, is the rule's.
        assert!(both("{query: x}", "{false_positives: [Backups]}").is_empty());
        assert!(both("{false_positives: [Backups]}", "{level: high}").is_empty());
        for text in [
            // No field for it on these platforms.
            "metadata: {schema: rule::1.1}\nconfigurations: {sentinel: {query: x}}\n",
            "metadata: {schema: rule::1.1}\nconfigurations: {harfanglab: {yara: {}}}\n",
            "metadata: {schema: rule::1.1}\nconfigurations: {elastic: ~}\n",
            "metadata: {schema: rule::1.1}\n",
            // Not a rule, or not known to be one.
            "metadata: {schema: threat::1.0}\nconfigurations: {elastic: {}}\n",
            "configurations: {elastic: {}}\n",
        ] {
            assert!(found(text).is_empty(), "{text}");
        }
    }

    #[test]
    fn a_file_with_nothing_in_it_has_no_finding() {
        assert!(found("").is_empty());
    }
}
