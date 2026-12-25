use std::collections::BTreeMap;

use opentide_analysis::robustness::{Kind, Level, Log, Relation, Set, System};

use super::*;
use crate::corpus::cli::repo_root;

fn lists() -> Lists {
    Lists::read(&texts(&repo_root()).unwrap()).unwrap()
}

/// Sources that hold what the lists hold, and enough more for the readers to trust them.
fn like(lists: &Lists) -> Upstream {
    let mut parser = String::new();
    for option in &lists.options {
        // Each form as an option of its own reads back as the same forms.
        for form in &option.forms {
            let _ = write!(parser, "MatchSwitch(key, \"{form}\", \"{form}\") || ");
        }
        parser.push('\n');
    }
    let mut session = String::new();
    for alias in &lists.aliases {
        for form in alias
            .forms
            .iter()
            .filter(|form| !["curl", "wget"].contains(&form.as_str()))
        {
            let _ = writeln!(
                session,
                "new SessionStateAliasEntry(\"{form}\", \"{}\"),",
                alias.command
            );
        }
    }
    let mut operations: BTreeSet<String> = (0..1000).map(|i| format!("Other{i}")).collect();
    let mut page = String::new();
    for set in &lists.operations {
        operations.extend(set.core.iter().chain(&set.also).cloned());
    }
    for set in &lists.programs {
        if let Some(tool) = set.name.strip_prefix("Sysinternals ") {
            let _ = write!(
                page,
                "<A>{}.EXE</A><A>{tool}64.exe</A>",
                tool.to_uppercase()
            );
        }
    }
    Upstream {
        powershell: "0123456789abcdef".to_owned(),
        parser,
        session,
        operations,
        sysinternals: page,
    }
}

/// "Done when" of the lists: each set has a source and a relation, no source is one of the three
/// GPL projects, and the files are Appendix A of RFC 0044 apart from the changes written down.
#[test]
fn the_lists_keep_their_rules_and_match_the_appendix() {
    assert_eq!(checked(&repo_root()).unwrap(), Vec::<String>::new());
}

fn a_set() -> Set {
    let lists = lists();
    let set = lists
        .programs
        .iter()
        .find(|set| set.level.is_none())
        .unwrap()
        .clone();
    assert_eq!(set.names, Some(1));
    set
}

/// The problems of the real lists with one set replaced.
fn wrong(change: impl FnOnce(&mut Set)) -> Vec<String> {
    let mut set = a_set();
    "Mine".clone_into(&mut set.name);
    change(&mut set);
    let mut lists = lists();
    lists.programs = vec![set];
    check::problems(&lists)
}

#[test]
fn a_set_that_breaks_a_rule_is_said() {
    let of = |text: &str| vec![format!("programs: Mine (windows): {text}")];
    assert_eq!(wrong(|_| ()), Vec::<String>::new());
    assert_eq!(wrong(|set| set.sources.clear()), of("no source"));
    let address = "https://example.com/a".to_owned();
    assert_eq!(
        wrong(|set| set.sources = vec![address.clone(), address.to_uppercase()]),
        of("`HTTPS://EXAMPLE.COM/A` is there twice")
    );
    assert_eq!(
        wrong(|set| set.sources = vec!["a book".to_owned()]),
        of("`a book` is not an address")
    );
    assert_eq!(
        wrong(|set| set.sources = vec!["http://example.com".to_owned()]),
        Vec::<String>::new()
    );
    for (source, name) in [
        ("https://lolbas-project.github.io/", "lolbas"),
        ("https://GTFOBins.github.io/", "gtfobins"),
        ("https://www.loobins.io/", "loobins"),
        (
            "https://github.com/elastic/detection-rules",
            "elastic/detection-rules",
        ),
        ("https://github.com/SigmaHQ/sigma", "sigmahq"),
        (
            "https://github.com/api0cradle/UltimateAppLockerByPassList",
            "ultimateapplockerbypasslist",
        ),
    ] {
        assert_eq!(
            wrong(|set| set.sources = vec![source.to_owned()]),
            of(&format!("{source}: `{name}` cannot be a source"))
        );
    }
    let names = "`names` is a number of its members, and a lookup has none";
    assert_eq!(wrong(|set| set.names = None), of(names));
    assert_eq!(wrong(|set| set.names = Some(0)), of(names));
    let every = |set: &mut Set| set.names = Some(set.core.len() + set.also.len());
    assert_eq!(wrong(every), Vec::<String>::new());
    assert_eq!(
        wrong(|set| set.names = Some(set.core.len() + set.also.len() + 1)),
        of(names)
    );
    assert_eq!(wrong(|set| set.level = Some(Level::Lookup)), of(names));
    let lookup = |set: &mut Set| (set.level, set.names) = (Some(Level::Lookup), None);
    assert_eq!(wrong(lookup), Vec::<String>::new());
    assert_eq!(
        wrong(|set| set.code = Some("else".to_owned())),
        of("a `code` is `alternative_missing`, or left out")
    );
    assert_eq!(
        wrong(|set| (set.core, set.also) = (vec![], vec!["a".to_owned(), "b".to_owned()])),
        of("no `core` member")
    );
    assert_eq!(
        wrong(|set| (set.core, set.also) = (vec!["a".to_owned()], vec![])),
        of("a set has two members or more")
    );
    assert_eq!(
        wrong(|set| (set.core, set.also) = (vec!["a".to_owned()], vec!["A".to_owned()])),
        of("`A` is there twice")
    );
    assert_eq!(
        wrong(|set| set.kind = Some(Kind::Path)),
        of("a place has a `kind`, and no other set")
    );
    let place = "an operation has a `log`, and every other set a `system`";
    assert_eq!(wrong(|set| set.log = Some(Log::AwsCloudtrail)), of(place));
    assert_eq!(
        wrong(|set| set.system = None),
        vec![format!("programs: Mine (): {place}")]
    );
}

#[test]
fn a_row_that_is_there_twice_or_empty_is_said() {
    let whole = lists();
    let mut lists = whole.clone();
    lists.programs = vec![a_set(), a_set()];
    let set = &lists.programs[0];
    let same = format!("programs: {} (windows): there are two of it", set.name);
    assert_eq!(check::problems(&lists), [same]);
    // The same name on another system is another set.
    lists.programs[1].system = Some(System::Linux);
    assert_eq!(check::problems(&lists), Vec::<String>::new());

    let mut lists = whole.clone();
    let form = lists.options[0].forms[0].clone();
    lists.options[1].forms.push(form.clone());
    let option = lists.options[1].name.clone();
    lists.options[2].forms.clear();
    let bare = lists.options[2].name.clone();
    let twice = format!("spellings: {option}: `{form}` is there twice");
    assert_eq!(
        check::problems(&lists),
        [twice, format!("spellings: {bare}: no form")]
    );

    let mut lists = whole.clone();
    let form = lists.aliases[0].forms[0].clone();
    lists.aliases[1].forms.push(form.clone());
    let command = lists.aliases[1].command.clone();
    let twice = format!("spellings: {command}: `{form}` is there twice");
    assert_eq!(check::problems(&lists), [twice]);

    // Two rows of one name are two, also when their forms differ.
    let mut lists = whole.clone();
    let (mut option, mut alias) = (lists.options[0].clone(), lists.aliases[0].clone());
    option.forms = vec!["zz".to_owned()];
    alias.forms = vec!["zz".to_owned()];
    let same =
        [&option.name, &alias.command].map(|of| format!("spellings: {of}: there are two of it"));
    lists.options.push(option);
    lists.aliases.push(alias);
    assert_eq!(check::problems(&lists), same);

    let mut lists = whole.clone();
    let mut tool = lists.tools[0].clone();
    let place = format!("spellings: {}, {}", tool.tool, tool.job);
    tool.forms.clear();
    tool.sources.clear();
    lists.tools.push(tool);
    let form = lists.tools[1].forms[0].clone();
    lists.tools[1].forms.push(form.clone());
    let other = format!("spellings: {}, {}", lists.tools[1].tool, lists.tools[1].job);
    assert_eq!(
        check::problems(&lists),
        [
            format!("{other}: `{form}` is there twice"),
            format!("{place}: there are two of it"),
            format!("{place}: no form"),
            format!("{place}: no source"),
        ]
    );

    let mut lists = whole;
    let (field, source) = (lists.fields[0].clone(), lists.sources[0].clone());
    lists.fields.push(field.clone());
    lists.sources.push(source.clone());
    let twice = format!(
        "fields: {} ({}) is there twice",
        field.name,
        said(&field.schema)
    );
    let found = check::problems(&lists);
    assert_eq!(
        found,
        [
            twice,
            format!("fields: source {} is there twice", source.name)
        ]
    );
}

#[test]
fn a_table_that_no_list_reads_is_an_error() {
    let root = tempfile::tempdir().unwrap();
    for (file, table) in [
        ("programs", "set"),
        ("operations", "set"),
        ("places", "set"),
        ("spellings", "option"),
        ("fields", "field"),
    ] {
        workspace(root.path());
        let path = format!("{FOLDER}/{file}.toml");
        let text = read(&root.path().join(&path)).unwrap();
        put(
            root.path(),
            &path,
            &format!("{text}\n[[{table}]]\nname = \"a\"\n"),
        );
        let error = format!("{:#}", checked(root.path()).unwrap_err());
        assert!(error.starts_with(&format!("{file}.toml: ")), "{error}");
        assert!(
            error.contains(&format!("unknown field `{table}`")),
            "{error}"
        );
    }
}

#[test]
fn a_difference_from_the_appendix_needs_a_reason() {
    let root = repo_root();
    let appendix = testdata(&root, "appendix-a.md").unwrap();
    let changes = appendix::changes(&testdata(&root, "changes.toml").unwrap()).unwrap();
    let unexplained =
        |lists: &Lists, changes: &[Change]| appendix::unexplained(lists, &appendix, changes);
    let lists = lists();
    let first = changes[0].clone();
    let shown = format!("{}: {} ({})", first.file, first.name, first.system);
    assert_eq!(
        unexplained(&lists, &changes[1..]).unwrap(),
        [format!(
            "{shown} differs from Appendix A, and changes.toml does not say why"
        )]
    );

    let mut more = changes.clone();
    more[0].why = " ".to_owned();
    more.push(first);
    let change = |file: &str, name: &str, system: &str| Change {
        file: file.to_owned(),
        name: name.to_owned(),
        system: system.to_owned(),
        why: "Because.".to_owned(),
    };
    more.push(change("programs", "Nothing", "windows"));
    more.push(change("spellings", "-command", ""));
    assert_eq!(
        unexplained(&lists, &more).unwrap(),
        [
            format!("{shown}: the change has no reason"),
            format!("{shown}: changed twice"),
            "spellings: -command is as in Appendix A, and changes.toml says it changed".to_owned(),
            "programs: Nothing (windows) is in no list, and changes.toml names it".to_owned(),
        ]
    );

    // Every column that the appendix has is compared.
    let differs = |edit: &dyn Fn(&mut Lists)| {
        let mut other = lists.clone();
        edit(&mut other);
        unexplained(&other, &changes).unwrap().len()
    };
    let same = |lists: &Lists| {
        let excused = |set: &Set| changes.iter().any(|change| change.name == set.name);
        let at = lists
            .programs
            .iter()
            .position(|s| s.level.is_none() && !excused(s));
        at.unwrap()
    };
    let at = same(&lists);
    let tool = lists.tools.iter().position(|tool| {
        !changes
            .iter()
            .any(|change| change.name == tool.tool && change.system == tool.job)
    });
    let tool = tool.unwrap();
    assert_eq!(differs(&|_| ()), 0);
    assert_eq!(differs(&|l| l.programs[at].relation = Relation::Link), 1);
    assert_eq!(differs(&|l| l.programs[at].level = Some(Level::Lookup)), 1);
    assert_eq!(differs(&|l| l.programs[at].names = Some(9)), 1);
    assert_eq!(differs(&|l| l.programs[at].code = None), 1);
    assert_eq!(differs(&|l| l.programs[at].core.clear()), 1);
    assert_eq!(differs(&|l| l.programs[at].also.clear()), 1);
    assert_eq!(differs(&|l| l.programs[at].sources.clear()), 1);
    assert_eq!(differs(&|l| l.programs[at].note = None), 1);
    assert_eq!(differs(&|l| l.programs[at].system = Some(System::Any)), 2);
    assert_eq!(differs(&|l| l.options[0].forms.clear()), 1);
    assert_eq!(differs(&|l| l.aliases[0].forms.clear()), 1);
    assert_eq!(differs(&|l| l.tools[tool].forms.clear()), 1);
    assert_eq!(differs(&|l| l.tools[tool].sources.clear()), 1);
    assert_eq!(
        differs(&|l| l.tools[tool].note = Some("Else".to_owned())),
        1
    );
    assert_eq!(differs(&|l| l.fields[0].note = Some("Else".to_owned())), 1);
    assert_eq!(
        differs(&|l| l.fields[0].writer = l.fields[l.fields.len() - 1].writer),
        1
    );
}

#[test]
fn an_appendix_that_does_not_read_is_an_error() {
    let lists = lists();
    let appendix = testdata(&repo_root(), "appendix-a.md").unwrap();
    let error = |text: &str| {
        appendix::unexplained(&lists, text, &[])
            .unwrap_err()
            .to_string()
    };
    let end = "\n\n**Sysinternals.** `a.exe`\n";
    assert_eq!(
        error("no table"),
        "Appendix A: no paragraph on Sysinternals"
    );
    assert_eq!(
        error(&format!("| What | Else |\n|---|---|\n| a | b |{end}")),
        "Appendix A: a row of `What` that does not read: | a | b |"
    );
    let set = "| Set | System | When | Core | Also |\n|---|---|---|---|---|\n";
    assert_eq!(
        error(&format!(
            "### A.1 x\n\n{set}| no link | Windows | x | `a` | `b` |{end}"
        )),
        "Appendix A: no link in `no link`"
    );
    assert_eq!(
        error(&format!(
            "### A.1 x\n\n{set}| [a](https://b) | Amiga | x | `a` | `b` |{end}"
        )),
        "Appendix A: what is `Amiga`?"
    );
    assert_eq!(
        error(&format!(
            "| Field | Note |\n|---|---|\n| `nobody` | x. |{end}"
        )),
        "Appendix A: a note on `nobody`, which no schema has"
    );
    assert!(appendix.contains("| Field |"));
    assert!(appendix::changes("[[changes]]\nelse = 1").is_err());
}

#[test]
fn sources_that_hold_the_same_change_nothing() {
    let texts = texts(&repo_root()).unwrap();
    let outcome = sync::compare(&texts, &like(&lists())).unwrap();
    assert_eq!(outcome.changes, []);
    assert_eq!(outcome.gone, Vec::<String>::new());
    assert_eq!(outcome.texts, texts);
}

#[test]
fn what_a_source_has_more_is_written_into_the_list() {
    let (texts, before) = (texts(&repo_root()).unwrap(), lists());
    let mut upstream = like(&before);
    // A longer option, an option we leave out, a new alias of a command with one, one of a
    // command without, and a new tool; one that has no 64-bit build is not a pair.
    upstream
        .parser
        .push_str("MatchSwitch(switchKey, \"brandnew\", \"bran\")\n");
    upstream
        .parser
        .push_str("MatchSwitch(switchKey, \"servermode\", \"s\")\n");
    let had = &before.aliases[0];
    let _ = write!(
        upstream.session,
        "new SessionStateAliasEntry(\n \"zz\", \"{}\"), new SessionStateAliasEntry(\"yy\", \
         \"New-Thing\", \"\"), new SessionStateAliasEntry(\"yy\", \"New-Thing\", \"\")",
        had.command
    );
    upstream
        .sysinternals
        .push_str(">newtool.exe<>NewTool64.exe<>single.exe<>odd64.exe<");
    let outcome = sync::compare(&texts, &upstream).unwrap();
    let after = Lists::read(&outcome.texts).unwrap();

    let forms = |lists: &Lists, name: &str| {
        lists
            .options
            .iter()
            .find(|o| o.name == name)
            .map(|o| o.forms.clone())
    };
    let new = ["bran", "brand", "brandn", "brandne", "brandnew"].map(str::to_owned);
    assert_eq!(forms(&after, "-brandnew"), Some(new.to_vec()));
    assert_eq!(forms(&after, "-servermode"), None);
    let mut more = had.forms.clone();
    more.push("zz".to_owned());
    assert_eq!(after.aliases[0].forms, more);
    let last = after.aliases.last().unwrap();
    assert_eq!(
        (last.command.as_str(), last.forms.as_slice()),
        ("New-Thing", &["yy".to_owned()][..])
    );
    let tool = after.programs.last().unwrap();
    assert_eq!(tool.name, "Sysinternals newtool");
    assert_eq!(tool.core, ["newtool.exe", "newtool64.exe"]);
    assert_eq!(after.programs.len(), before.programs.len() + 1);
    assert_eq!(after.powershell, "0123456789abcdef");
    assert_eq!(check::problems(&after), Vec::<String>::new());
    let said: Vec<_> = outcome
        .changes
        .iter()
        .map(|c| {
            (
                c.file.as_str(),
                c.name.as_str(),
                c.system.as_str(),
                c.why.as_str(),
            )
        })
        .collect();
    let takes = "PowerShell takes more at 0123456.";
    assert_eq!(
        said,
        [
            ("spellings", "-brandnew", "", takes),
            ("spellings", had.command.as_str(), "", takes),
            ("spellings", "New-Thing", "", takes),
            (
                "programs",
                "Sysinternals newtool",
                "windows",
                "https://live.sysinternals.com/ has it."
            ),
        ]
    );
    // Nothing else moved: written again, it is the same.
    let again = sync::compare(&outcome.texts, &upstream).unwrap();
    assert_eq!((again.texts, again.changes), (outcome.texts, vec![]));
}

#[test]
fn an_option_is_named_by_its_longest_name_and_the_first_of_two() {
    let (texts, mut upstream) = (texts(&repo_root()).unwrap(), like(&lists()));
    upstream.parser.push_str(
        "MatchSwitch(k, \"zy\", \"zy\") || MatchSwitch(k, \"zyx\", \"zyx\") || \
         MatchSwitch(k, \"zyw\", \"zyw\")\n",
    );
    let outcome = sync::compare(&texts, &upstream).unwrap();
    let last = Lists::read(&outcome.texts).unwrap().options.pop().unwrap();
    assert_eq!(
        (last.name.as_str(), last.forms.concat().as_str()),
        ("-zyx", "zyzyxzyw")
    );
}

#[test]
fn a_line_of_a_list_has_a_hundred_characters_at_most() {
    let of = |second: usize| {
        let texts = ["a".repeat(38), "b".repeat(second), "c".repeat(60)];
        let text = sync::listed("forms", &texts);
        text.lines().map(str::len).collect::<Vec<_>>()
    };
    assert_eq!(of(51), [9, 100, 67, 1]);
    assert_eq!(of(52), [9, 45, 59, 67, 1]);
    // On one line, when that is no longer.
    let one = |length: usize| sync::listed("forms", &["a".repeat(length)]).lines().count();
    assert_eq!((one(88), one(89)), (1, 3));
}

#[test]
fn a_long_list_of_forms_is_wrapped() {
    let (texts, before) = (texts(&repo_root()).unwrap(), lists());
    let mut upstream = like(&before);
    let name = "averyveryverylongoptionname";
    let _ = writeln!(upstream.parser, "MatchSwitch(switchKey, \"{name}\", \"a\")");
    let outcome = sync::compare(&texts, &upstream).unwrap();
    let (_, item) = outcome
        .texts
        .spellings
        .split_once("name = \"-averyvery")
        .unwrap();
    let item = item.split("\n\n").next().unwrap();
    assert!(
        item.contains("\"\nforms = [\n    \"a\", \"av\", "),
        "{item}"
    );
    assert!(
        item.trim_end()
            .ends_with("\"averyveryverylongoptionname\",\n]"),
        "{item}"
    );
    // As long as a line may be, and no longer: the next form would not fit on any but the last.
    let lines: Vec<&str> = item
        .lines()
        .skip(2)
        .take_while(|line| *line != "]")
        .collect();
    assert!(
        lines
            .iter()
            .all(|line| line.starts_with("    \"") && line.len() <= 100),
        "{item}"
    );
    for two in lines.windows(2) {
        let next = two[1].trim_start().split(' ').next().unwrap();
        assert!(two[0].len() + 1 + next.len() > 100, "{item}");
    }
    let after = Lists::read(&outcome.texts).unwrap();
    assert_eq!(after.options.last().unwrap().forms.len(), name.len());
}

#[test]
fn what_a_source_lost_is_only_said() {
    let texts = texts(&repo_root()).unwrap();
    let before = lists();
    let mut upstream = like(&before);
    let aws = |set: &&Set| set.log == Some(Log::AwsCloudtrail);
    let set = before.operations.iter().find(aws).unwrap();
    upstream.operations.remove(&set.core[0]);
    let holds = |s: &&Set| s.core.iter().chain(&s.also).any(|n| *n == set.core[0]);
    let mut gone: Vec<String> = before
        .operations
        .iter()
        .filter(aws)
        .filter(holds)
        .map(|s| format!("botocore has no `{}` ({})", set.core[0], s.name))
        .collect();
    upstream.parser = upstream
        .parser
        .lines()
        .skip(1)
        .collect::<Vec<_>>()
        .join("\n");
    let option = &before.options[0];
    let lost = option
        .forms
        .iter()
        .map(|f| format!("PowerShell has no `{f}` for `{}`", option.name));
    gone.splice(0..0, lost);
    let first = before
        .programs
        .iter()
        .find_map(|s| s.name.strip_prefix("Sysinternals "))
        .unwrap();
    upstream.sysinternals = upstream
        .sysinternals
        .replace(&format!(">{first}64.exe<"), "");
    gone.push(format!(
        "https://live.sysinternals.com/ has no `{first}` with a 64-bit build"
    ));
    let outcome = sync::compare(&texts, &upstream).unwrap();
    assert_eq!(outcome.gone, gone);
    assert_eq!((outcome.texts, outcome.changes), (texts, vec![]));
}

#[test]
fn a_source_that_no_longer_reads_is_an_error() {
    let texts = texts(&repo_root()).unwrap();
    let error = |change: &dyn Fn(&mut Upstream)| {
        let mut upstream = like(&lists());
        change(&mut upstream);
        sync::compare(&texts, &upstream).unwrap_err().to_string()
    };
    let changed = "its layout must have changed";
    assert!(error(&|u| u.parser.clear()).ends_with(&format!("116 aliases: {changed}")));
    assert!(error(&|u| u.session.clear()).starts_with("PowerShell has 24 options and 0 aliases"));
    assert_eq!(
        error(&|u| u.operations = (0..999).map(|i| i.to_string()).collect()),
        format!("botocore has 999 operations: {changed}")
    );
    assert!(error(&|u| u.sysinternals.clear()).contains("has 0 tools with a 64-bit build"));
}

fn query(language: &str, schema: Schema, text: &str) -> Query {
    Query {
        schema,
        language: language.to_owned(),
        text: text.to_owned(),
    }
}

fn mined(queries: &[Query]) -> Vec<(String, String)> {
    let many: Vec<Query> = queries
        .iter()
        .flat_map(|q| std::iter::repeat_n(q.clone(), mine::RULES))
        .collect();
    let found = mine::pairs(&lists(), &many);
    assert!(found.values().all(|rules| *rules == mine::RULES));
    found.into_keys().collect()
}

fn pair(a: &str, b: &str) -> Pair {
    (a.to_owned(), b.to_owned())
}

#[test]
fn names_that_one_condition_lists_are_pairs() {
    let ab = vec![pair("aa.exe", "bb.exe")];
    let kql = |text: &str| mined(&[query("kql", Schema::Microsoft, text)]);
    assert_eq!(
        kql(r#"T | where FileName in ("BB.exe", "aa.exe", "aa.exe")"#),
        ab
    );
    assert_eq!(
        kql(r#"T | where FileName == "aa.exe" or FileName == "bb.exe""#),
        ab
    );
    assert_eq!(
        kql(r#"T | where FolderPath endswith @"\aa.exe" or FolderPath endswith "bb.exe""#),
        ab
    );
    assert_eq!(
        kql(r#"T | where tolower(FileName) in ("aa.exe", "bb.exe")"#),
        ab
    );
    assert_eq!(
        kql(r#"T | where RemotePort == 1 and FileName in ("aa.exe", "bb.exe")"#),
        ab
    );
    // A command line holds more than a program's name.
    assert_eq!(
        kql(r#"T | where ProcessCommandLine in ("aa.exe", "bb.exe")"#),
        []
    );
    let starts = r#"T | where FileName startswith "aa.exe" or FileName startswith "bb.exe""#;
    assert_eq!(kql(starts), []);
    // Two conditions, another field, no name, or an exclusion.
    assert_eq!(
        kql(r#"T | where FileName == "aa.exe" and FolderPath == "bb.exe""#),
        []
    );
    assert_eq!(
        kql(r#"T | where FileName == "aa.exe" or FolderPath == "bb.exe""#),
        []
    );
    assert_eq!(kql(r#"T | where RemoteUrl in ("aa.exe", "bb.exe")"#), []);
    assert_eq!(kql(r#"T | where FileName in ("a b.exe", "bb.exe")"#), []);
    assert_eq!(kql(r#"T | where FileName !in ("aa.exe", "bb.exe")"#), []);
    assert_eq!(
        kql(r#"T | where not(FileName in ("aa.exe", "bb.exe"))"#),
        []
    );
    assert_eq!(
        kql(r#"T | where not(FileName == "aa.exe" or FileName == "bb.exe")"#),
        []
    );
    let sigma = "logsource:\n  category: process_creation\ndetection:\n  s:\n    \
                 Image|endswith: ['\\aa.exe', '\\bb.exe']\n  condition: s\n";
    assert_eq!(mined(&[query("sigma", Schema::Sigma, sigma)]), ab);
    let spl = r#"search Processes.process_name IN ("aa.exe", "bb.exe")"#;
    assert_eq!(mined(&[query("spl", Schema::SplunkCim, spl)]), ab);
    let eql = r#"process where process.name : ("aa*.exe", "*bb.exe", "cc.exe")"#;
    let found = mined(&[query("eql", Schema::Ecs, eql)]);
    assert_eq!(found, [pair("bb.exe", "cc.exe")]);
    // A language or a text that does not read is left out.
    assert_eq!(mined(&[query("cobol", Schema::Ecs, eql)]), []);
}

#[test]
fn a_pair_counts_once_a_rule_and_from_enough_rules() {
    let one = query(
        "kql",
        Schema::Microsoft,
        r#"T | where FileName in ("aa.exe", "bb.exe") | where FileName in ("bb.exe", "aa.exe")"#,
    );
    let few = vec![one.clone(); mine::RULES - 1];
    assert_eq!(mine::pairs(&lists(), &few), BTreeMap::new());
    let enough = BTreeMap::from([(pair("aa.exe", "bb.exe"), mine::RULES)]);
    assert_eq!(mine::pairs(&lists(), &vec![one; mine::RULES]), enough);
}

#[test]
fn a_pair_in_a_set_is_known() {
    let of = |pairs: &[(&str, &str)]| -> Vec<Pair> {
        let pairs = pairs.iter().map(|(a, b)| (pair(a, b), 9)).collect();
        mine::unknown(&lists(), &pairs).into_keys().collect()
    };
    assert_eq!(of(&[("powershell.exe", "pwsh.exe")]), []);
    // One of a set's `core` and one of its `also`.
    assert_eq!(of(&[("powershell.exe", "powershell_ise.exe")]), []);
    assert_eq!(
        of(&[("certutil.exe", "net1.exe")]),
        [pair("certutil.exe", "net1.exe")]
    );
}

fn put(root: &Path, path: &str, text: &str) {
    let path = root.join(path);
    fs::create_dir_all(path.parent().unwrap()).unwrap();
    fs::write(path, text).unwrap();
}

/// A copy of the files that the command reads and writes.
fn workspace(root: &Path) {
    for name in ["programs", "operations", "places", "spellings", "fields"] {
        let path = format!("{FOLDER}/{name}.toml");
        put(root, &path, &read(&repo_root().join(&path)).unwrap());
    }
    for name in ["appendix-a.md", "changes.toml"] {
        put(
            root,
            &format!("{TESTDATA}/{name}"),
            &testdata(&repo_root(), name).unwrap(),
        );
    }
    put(
        root,
        &format!("{TESTDATA}/mined.toml"),
        "# Why.\n# More.\npairs = []\n",
    );
}

fn git(folder: &Path, arguments: &[&str]) {
    let folder = folder.to_string_lossy();
    let name = ["-c", "user.name=a", "-c", "user.email=a@example.com"];
    output("git", &[&["-C", &*folder], &name[..], arguments].concat()).unwrap();
}

/// Small copies of the repositories and the page, as a host that `fetch` can clone from.
fn host(folder: &Path, upstream: &Upstream) {
    let file = |of: &Repository, path: &str, text: &str| {
        put(&folder.join(of.name), path, text);
    };
    let engine = "src/System.Management.Automation/engine/InitialSessionState.cs";
    file(&POWERSHELL, engine, &upstream.session);
    let parser = "src/Microsoft.PowerShell.ConsoleHost/host/msh/CommandLineParameterParser.cs";
    file(&POWERSHELL, parser, &upstream.parser);
    file(&POWERSHELL, "docs/other.txt", "not fetched");
    let operations: BTreeMap<_, _> = upstream.operations.iter().map(|name| (name, 1)).collect();
    let service = serde_json::json!({ "operations": operations }).to_string();
    file(
        &BOTOCORE,
        "botocore/data/s3/2006-03-01/service-2.json",
        &service,
    );
    let rule = "[rule]\nlanguage = \"eql\"\nquery = 'any where process.name in (\"aa\", \"bb\")'\n";
    file(&ELASTIC, "rules/one.toml", rule);
    file(&ELASTIC, "rules/none.toml", "[rule]\nlanguage = \"eql\"\n");
    file(&ELASTIC, "rules/other.toml", "[else]\n");
    file(&ELASTIC, "rules/readme.md", "no rule");
    let kql = "T | where FileName in ('aa', 'bb')";
    for i in 0..mine::RULES {
        file(
            &SENTINEL,
            &format!("Detections/{i}.yaml"),
            &format!("query: \"{kql}\"\n"),
        );
    }
    file(&SENTINEL, "Detections/none.yaml", "name: no query\n");
    file(
        &SPLUNK,
        "detections/one.yml",
        "search: search process_name IN (aa, bb)\n",
    );
    file(&SIGMA, "rules/windows/one.yml", "title: One\n");
    for of in [POWERSHELL, BOTOCORE, ELASTIC, SIGMA, SENTINEL, SPLUNK] {
        let folder = folder.join(of.name);
        git(&folder, &["init", "-q"]);
        git(&folder, &["add", "."]);
        git(&folder, &["commit", "-q", "-m", "all"]);
    }
    put(folder, "page.html", &upstream.sysinternals);
}

#[test]
fn sync_fetches_says_and_writes_what_is_new() {
    let (host_, cache) = (tempfile::tempdir().unwrap(), tempfile::tempdir().unwrap());
    let (root, cache) = (tempfile::tempdir().unwrap(), cache.path());
    let root = root.path();
    workspace(root);
    let mut upstream = like(&lists());
    upstream
        .sysinternals
        .push_str(">newtool.exe<>newtool64.exe<");
    upstream.operations.remove("StopLogging");
    host(host_.path(), &upstream);
    let url = format!("file://{}", host_.path().display());
    let page = format!("{url}/page.html");
    fetch(cache, &url, &page).unwrap();
    // Only the folders that are read are fetched, and what is there is not fetched again.
    assert!(!POWERSHELL.folder(cache).join("docs").exists());
    fetch(cache, "file:///nowhere", "file:///nowhere").unwrap();

    let read_queries = queries(cache).unwrap();
    let count = |schema| read_queries.iter().filter(|q| q.schema == schema).count();
    assert_eq!(count(Schema::Ecs), 1);
    assert_eq!(count(Schema::Microsoft), mine::RULES);
    assert_eq!((count(Schema::SplunkCim), count(Schema::Sigma)), (1, 1));

    let sync = |write| Cmd::Sync {
        write,
        cache: Some(cache.to_owned()),
    };
    let news = compared(root, cache).unwrap();
    let stop: Vec<String> = lists()
        .operations
        .iter()
        .filter(|set| set.log == Some(Log::AwsCloudtrail))
        .filter(|set| {
            set.core
                .iter()
                .chain(&set.also)
                .any(|name| name == "StopLogging")
        })
        .map(|set| format!("- botocore has no `StopLogging` ({})\n", set.name))
        .collect();
    assert!(!stop.is_empty());
    assert_eq!(
        news.summary,
        format!(
            "## The evasion lists and their sources\n\
             \n### Written into the lists\n\n\
             - `Sysinternals newtool` in programs.toml. https://live.sysinternals.com/ has it.\n\
             \n### In a list, and no longer in its source\n\n{}\
             \n### Listed together by 10 public rules or more, and in no set\n\n\
             - `aa` and `bb`, in 12\n",
            stop.concat()
        )
    );
    let files: Vec<&str> = news.files.iter().map(|(path, _)| path.as_str()).collect();
    assert_eq!(
        files,
        [
            "data/catalogs/robustness/programs.toml",
            "crates/testdata/robustness/changes.toml",
            "crates/testdata/robustness/mined.toml",
        ]
    );
    assert!(!run(root, &sync(false)).unwrap());
    assert!(run(root, &sync(true)).unwrap());
    assert_eq!(
        testdata(root, "mined.toml").unwrap(),
        "# Why.\n# More.\npairs = [\n    [\"aa\", \"bb\"],\n]\n"
    );
    assert!(run(root, &Cmd::Check).unwrap());
    // Asked about once: the second time nothing is new, and what is gone changes no file.
    assert!(run(root, &sync(false)).unwrap());

    // A pair that a set holds by now leaves the file.
    let known = "pairs = [[\"aa\", \"bb\"], [\"powershell.exe\", \"pwsh.exe\"]]\n";
    put(root, &format!("{TESTDATA}/mined.toml"), known);
    let news = compared(root, cache).unwrap();
    assert!(news.summary.ends_with(
        "\n### In a set by now, so no longer in mined.toml\n\n- `powershell.exe` and `pwsh.exe`\n"
    ));
    assert!(run(root, &sync(true)).unwrap());
    assert!(!testdata(root, "mined.toml").unwrap().contains("pwsh"));

    // A repository whose rules moved is not read as one with nothing new.
    let folder = SPLUNK.folder(cache);
    fs::remove_dir_all(folder.join("detections")).unwrap();
    let error = compared(root, cache).err().unwrap().to_string();
    let moved = "splunk/security_content has no query: its layout must have changed";
    assert_eq!(error, moved);

    // A clone that stopped half way is not read either: it is fetched again.
    fs::rename(&folder, folder.with_extension("part")).unwrap();
    fetch(cache, &url, &page).unwrap();
    assert!(folder.join("detections/one.yml").is_file());
    assert!(!folder.with_extension("part").exists());
}

#[test]
fn a_summary_without_news_says_so() {
    let (host_, root) = (tempfile::tempdir().unwrap(), tempfile::tempdir().unwrap());
    let cache = tempfile::tempdir().unwrap();
    workspace(root.path());
    put(
        root.path(),
        &format!("{TESTDATA}/mined.toml"),
        "pairs = [[\"aa\", \"bb\"]]\n",
    );
    host(host_.path(), &like(&lists()));
    let url = format!("file://{}", host_.path().display());
    fetch(cache.path(), &url, &format!("{url}/page.html")).unwrap();
    let news = compared(root.path(), cache.path()).unwrap();
    assert_eq!(
        news.summary,
        "## The evasion lists and their sources\n\nNothing is new.\n"
    );
    assert_eq!(news.files, []);
}

#[test]
fn a_change_is_written_down_once() {
    let change = |name: &str, system: &str| Change {
        file: "spellings".to_owned(),
        name: name.to_owned(),
        system: system.to_owned(),
        why: "It \"takes\" more.".to_owned(),
    };
    let text = with_changes("changes = []\n", &[]).unwrap();
    assert_eq!(text, "changes = []\n");
    let first = "[[changes]]\nfile = \"spellings\"\nname = \"a\"\nwhy = \"x\"\n";
    let news = [change("a", ""), change("a", "windows"), change("b", "")];
    let text = with_changes(first, &news).unwrap();
    let read = appendix::changes(&text).unwrap();
    assert_eq!(read[0].why, "x");
    assert_eq!(read[1..], news[1..]);
}

#[test]
fn a_file_that_does_not_read_and_a_command_that_fails_are_errors() {
    let empty = tempfile::tempdir().unwrap();
    let error = run(empty.path(), &Cmd::Check).unwrap_err().to_string();
    assert!(
        error.starts_with("read ") && error.ends_with("programs.toml"),
        "{error}"
    );
    let error = files(&empty.path().join("none"), "yml")
        .unwrap_err()
        .to_string();
    assert!(error.ends_with("none"), "{error}");
    let error = output("git", &["no-such-command"]).unwrap_err().to_string();
    assert!(
        error.starts_with("git no-such-command failed (exit status: 1): git: "),
        "{error}"
    );
    assert_eq!(
        output("no-such-program", &[]).unwrap_err().to_string(),
        "run no-such-program"
    );

    workspace(empty.path());
    put(
        empty.path(),
        &format!("{TESTDATA}/changes.toml"),
        "changes = []\n",
    );
    assert!(!run(empty.path(), &Cmd::Check).unwrap());
}
