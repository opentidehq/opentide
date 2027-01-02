//! Splunk's SPL.

use std::path::Path;

use opentide_core::splunk_macros::{Macro, MacroWorkspace, Origin, Sharing, Tenant};
use opentide_lower::spl::{Context, Macros, lower, profile};
use opentide_spl::Catalog;

use crate::common;

#[test]
fn census() {
    let of = Catalog::cached();
    let commands = of.commands.iter().map(|c| ("command", c.name.clone()));
    let functions = of
        .functions
        .iter()
        .map(|f| (f.kind.as_deref().unwrap_or("eval"), f.name.clone()));
    let options = of
        .options
        .iter()
        .map(|o| ("option", format!("{}:{}", o.command, o.name)));
    let macros = of.macros.iter().map(|m| ("macro", m.name.clone()));
    let all = commands.chain(functions).chain(options).chain(macros);
    common::census(profile(), all, &[]);
}

/// `with` is the time zone of the user the search runs as.
#[test]
fn cases() {
    common::cases(profile(), |case| {
        let context = Context {
            zone: Some(case.with.as_str().unwrap_or("UTC")),
            ..Context::default()
        };
        lower(&case.query, &context)
    });
}

/// The public rules and the searches Splunk's own parser was asked about.
fn corpus_of_searches() -> Vec<(String, String)> {
    let mut found = Vec::new();
    for (folder, only) in [
        ("corpus/spl", "__valid"),
        ("oracles/spl", ""),
        ("conformance/external/spl", ""),
    ] {
        let wanted = |name: &str| {
            Path::new(name).extension().is_some_and(|e| e == "spl")
                && !name.contains(".broken")
                && name.contains(only)
        };
        for (name, text) in crate::queries(folder, wanted) {
            // The corpus has a line of its own before the search.
            let search = match text.split_once('\n') {
                Some((head, rest)) if head.starts_with("``` prod:") => rest.to_owned(),
                _ => text,
            };
            found.push((name, search));
        }
    }
    found.sort();
    found
}

#[test]
fn corpus() {
    common::corpus(profile(), &corpus_of_searches(), |search| {
        lower(search, &Context::default())
    });
}

fn defined(name: &str, args: &[&str], definition: &str) -> Macro {
    Macro {
        name: name.to_owned(),
        args: args.iter().map(|a| (*a).to_owned()).collect(),
        definition: definition.to_owned(),
        iseval: false,
        validation: String::new(),
        description: String::new(),
        app: None,
        sharing: Sharing::Global,
        tenants: vec!["one".to_owned()],
        origin: Origin::File(0),
    }
}

/// A macro is read as its definition, and a part of the module says that it
/// comes from one; a macro nobody defined is a box.
#[test]
fn a_macro_is_its_definition() {
    let workspace = MacroWorkspace {
        macros: vec![
            defined("events_of", &["host"], "index=main h=$host$"),
            defined("allowed", &[], "search NOT u=svc OR u=root"),
        ]
        .into(),
        ..MacroWorkspace::default()
    };
    let tenant = Tenant {
        name: "one".to_owned(),
        app: "search".to_owned(),
    };
    let macros = Some(Macros {
        workspace: &workspace,
        tenant: &tenant,
        catalogue: &|_| Vec::new(),
    });
    let search = "`events_of(web1)` | `allowed` | stats count by u";
    let known = lower(search, &Context { macros, zone: None }).unwrap();
    assert_eq!(known.gave_up, None);
    let known = known.module.write();
    assert!(!known.contains("\"box\""), "{known}");
    assert!(known.contains("\"via\""), "{known}");
    assert!(known.contains("\"web1\""), "{known}");

    let unknown = lower(search, &Context::default()).unwrap();
    assert_eq!(unknown.gave_up, None);
    let unknown = unknown.module.write();
    assert!(unknown.contains("\"unresolved\""), "{unknown}");
}

/// A test right before a macro that writes nothing is where the test is, and
/// not over the call too.
#[test]
fn a_test_ends_before_an_empty_macro() {
    let workspace = MacroWorkspace {
        macros: vec![defined("nothing", &[], "")].into(),
        ..MacroWorkspace::default()
    };
    let tenant = Tenant {
        name: "one".to_owned(),
        app: "search".to_owned(),
    };
    let macros = Some(Macros {
        workspace: &workspace,
        tenant: &tenant,
        catalogue: &|_| Vec::new(),
    });
    let search = "index=main u=bob`nothing` | stats count";
    let lowered = lower(search, &Context { macros, zone: None }).unwrap();
    let module = lowered.module.write();
    assert!(module.contains("\"at\":[11,16]"), "{module}");
    assert!(!module.contains("\"at\":[11,25]"), "{module}");
}

/// A zone is a name of the IANA database. Another text says nothing, so the
/// zone is open, as without one: `PST` is no name, and `GMT-8` is 8 hours ahead
/// of UTC to a POSIX system.
#[test]
fn a_zone_with_no_name_is_open() {
    let written = |zone| {
        let context = Context { macros: None, zone };
        let search = "index=main | eval d=strftime(_time, \"%F\")";
        lower(search, &context).unwrap().module.write()
    };
    assert!(written(Some("Asia/Kolkata")).contains("Asia/Kolkata"));
    for other in ["PST", "GMT-8", "-8", ""] {
        assert_eq!(written(Some(other)), written(None), "{other}");
    }
}

/// `eval "a{f}"=1` sets the field that `a` and the value of `f` name, so
/// which one is not known (measured).
#[test]
fn a_field_named_by_a_value_is_a_box() {
    for search in [
        "index=main | eval \"a{f}\"=1",
        "index=main | eval b=1, \"{f}\"=2",
    ] {
        let lowered = lower(search, &Context::default()).unwrap();
        assert_eq!(lowered.gave_up, None, "{search}");
        let module = lowered.module.write();
        assert!(module.contains("\"box\""), "{module}");
        assert!(!module.contains("{f}\","), "{module}");
    }
}

/// A macro that more follows stands for a command, or for its start: what it makes of the rest
/// only the tenant knows, so the stage is the box of the macro, given the whole of it as written.
#[test]
fn a_macro_stage_is_the_box_of_its_macro() {
    for (search, stage) in [
        ("index=a | `m` by host", "`m` by host"),
        ("| `m` a=1", "`m` a=1"),
        (
            "index=a | `m`(x) a=1 OR (b=2 NOT c)",
            "`m`(x) a=1 OR (b=2 NOT c)",
        ),
        (
            "| `m` earliest=-1d [ search b=1 | where c>1 ]",
            "`m` earliest=-1d [ search b=1 | where c>1 ]",
        ),
    ] {
        let lowered = lower(search, &Context::default()).unwrap();
        assert_eq!(lowered.gave_up, None, "{search}");
        assert_eq!(lowered.mended, [] as [&str; 0], "{search}");
        let module = lowered.module.write();
        assert!(module.contains(r#""box":"`m`","#), "{search}: {module}");
        let given = format!(r#""args":[{{"const":"{stage}"}}],"why":"unresolved""#);
        assert!(module.contains(&given), "{search}: {module}");
        // Nothing of the terms after the macro is asked of the events.
        for term in [r#""field":"a""#, r#""field":"b""#, r#""field":"c""#] {
            assert!(!module.contains(term), "{search}: {module}");
        }
    }
}

/// A command whose words no module says is a box as a whole: a macro nobody
/// gave that stands for names, a word of several parts that is not all name, a
/// wildcard to sort by, and `head` with a number beside `limit`, which Splunk
/// refuses. `tail` has no row for `limit`.
#[test]
fn a_word_of_a_table_command_that_is_not_read_is_a_box() {
    for search in [
        "index=main | rename `names`",
        "index=main | rename `name` as b",
        "index=main | rename a as b `more`",
        "index=main | table `names`",
        "index=main | fillnull value=x\"c\" d",
        "index=main | sort limit=2\"a\"",
        "index=main | sort \"a\"b",
        "index=main | sort sum(*)",
        "index=main | sort 2 limit=1 limit=3 a",
        "index=main | rex (?<n>x\"y\")",
        "index=main | head 2 limit=4",
        "index=main | head limit=4 2",
        "index=main | dedup host user*",
        "index=main | table sum(`m`) host",
        "index=main | makemv delim=`m` host",
    ] {
        let lowered = lower(search, &Context::default()).unwrap();
        assert_eq!(lowered.gave_up, None, "{search}");
        let module = lowered.module.write();
        assert!(module.contains("\"box\""), "{search}: {module}");
    }
}

/// A test the lowering does not know is a box, never a test of something else: no term of an
/// event has a major breaker, and what `NOT` of such a term drops is something else.
#[test]
fn a_word_that_is_not_known_is_a_box() {
    let boxed = |query: &str| {
        let lowered = lower(query, &Context::default()).unwrap();
        lowered.module.write().contains("\"unsupported\"")
    };
    for query in [
        "index=a TERM(b\\)c)",
        "index=a TERM(b?c)",
        "index=a TERM(b--c)",
        "index=a TERM(b%2Cc)",
        "index=a TERM(b\u{e9}c)",
        "index=a TERM(b```c```)",
        "index=a TERM(\"b\"c)",
        "index=a \"f\"()",
        "index=a x=\"f\"()",
        "index=a x=\"f\"()g",
        "index=a x=TERM(b)",
        "index=a x IN (TERM(b))",
    ] {
        assert!(boxed(query), "{query}");
    }
    for query in [
        "index=a TERM(b)",
        "index=a TERM(b%2Dc-)",
        "index=a CASE(b\\.c)",
        "index=a \"f\"",
        "index=a x=\"f\"",
    ] {
        assert!(!boxed(query), "{query}");
    }
}

/// A `TERM` is a phrase under a `NOT` or an `OR`, and further down, where Splunk may also move it into
/// the search that reads the index. Where term and phrase differ, only Splunk can say.
#[test]
fn a_term_that_may_be_a_phrase_is_a_box_where_it_is_none() {
    let module = |query: &str| {
        let lowered = lower(query, &Context::default()).unwrap();
        lowered.module.write()
    };
    for query in [
        "index=a | search TERM(b.c)",
        "index=a NOT TERM(b.c)",
        "index=a (d OR TERM(b.c))",
        "index=a TERM(b.*)",
        "index=a TERM(*.c)",
    ] {
        let loose = module(query);
        for part in ["\"unsupported\"", "\"spl::term\"", "\"spl::word\""] {
            assert!(loose.contains(part), "{query}: {part}: {loose}");
        }
    }
    for query in [
        "index=a TERM(b.c)",
        "index=a TERM(*b.c*)",
        "index=a (d OR e) NOT f TERM(b.c)",
        "index=a | search TERM(b)",
        "index=a | search CASE(b.c)",
        "index=a | search x=1 [ search index=c TERM(b.c) | table y ]",
        "index=a | search x=1 [ tstats count where index=c TERM(b.c) by y | table y ]",
    ] {
        assert!(!module(query).contains("\"unsupported\""), "{query}");
    }
    // The subsearch does not say what the search around it is.
    let after = module("index=a | search [ search index=c d | table y ] TERM(b.c)");
    assert!(after.contains("\"unsupported\""), "{after}");
}

/// What only Splunk can say is asked by what is written, so two different parts never share an answer:
/// `tag::a IN (x) NOT tag::b IN (x)` would find nothing.
#[test]
fn two_boxes_of_different_parts_are_asked_apart() {
    let module = |query: &str| {
        let lowered = lower(query, &Context::default()).unwrap();
        lowered.module.write()
    };
    let lists = module("index=a a* IN (x) NOT b* IN (x)");
    for part in ["a* IN (x)", "b* IN (x)"] {
        assert!(
            lists.contains(&format!("{{\"const\":\"{part}\"}}")),
            "{lists}"
        );
    }
    let macros = module("index=a a IN (`m`) NOT b IN (`m`)");
    for field in ["a", "b"] {
        assert!(
            macros.contains(&format!("{{\"const\":\"{field}\"}}")),
            "{macros}"
        );
    }
    let searches = module("index=a a IN ([ search index=b ]) NOT b IN ([ search index=b ])");
    for field in ["a", "b"] {
        assert!(
            searches.contains(&format!("{{\"const\":\"{field}\"}}")),
            "{searches}"
        );
    }
    let words = module("index=a CASE(x*y) NOT x*y");
    assert!(words.contains("{\"const\":\"CASE\"}"), "{words}");
}

/// The older words, a sign that is not `=`, `IN`, a group and a subsearch set the window: nothing of it
/// is stated, not even by an `earliest` beside them, and none of them is a field. The terms stay.
#[test]
fn a_window_that_only_splunk_can_say_is_a_box_as_a_whole() {
    for query in [
        "index=a hoursago=2 x=1",
        "index=a earliest=-1h hoursago=3 x=1",
        "index=a latest>-1h x=1",
        "index=a earliest IN (-1h, -2h) x=1",
        "index=a starttime=01/01/2020:00:00:00 x=1",
        "| tstats count where index=a daysago=2 x=1",
        "index=a earliest=-1h (earliest=-3h) x=1",
        "index=a (hoursago=3) x=1",
        "index=a earliest=-1h (earliest IN (-3h)) x=1",
        "index=a earliest=-1h [ search index=b | table earliest ] x=1",
        "index=a earliest!=[ search a OR b | return y ] x=1",
        "index=a earliest IN ([ search a OR b | return y ], -1h) x=1",
        "index=a earliest=-1h hoursago=[ search a OR b | return y ] x=1",
        "| tstats count where index=a earliest IN ([ search a OR b | return y ]) x=1",
    ] {
        let lowered = lower(query, &Context::default()).unwrap();
        assert!(lowered.gave_up.is_none(), "{query}");
        let module: serde_json::Value = serde_json::from_str(&lowered.module.write()).unwrap();
        let mut node = &module["plans"]["main"];
        while node["node"] != "source" {
            node = &node["input"];
        }
        for (end, name) in [("from", "earliest"), ("to", "latest")] {
            assert_eq!(node["window"][end]["box"], name, "{query}: {node}");
        }
        let text = module.to_string();
        assert!(text.contains("\"field\":\"x\""), "{query}: {text}");
        for word in ["hoursago", "earliest", "daysago", "starttime"] {
            assert!(
                !text.contains(&format!("\"field\":\"{word}\"")),
                "{query}: {text}"
            );
        }
    }
}

/// What sets the window of one search is not said of another.
#[test]
fn a_window_within_a_condition_is_of_that_search_alone() {
    let query =
        "index=a (earliest=-3h) | append [ search index=b earliest=-1h ] | search (earliest=-1h)";
    let lowered = lower(query, &Context::default()).unwrap();
    let text = lowered.module.write();
    assert_eq!(text.matches("\"box\":\"latest\"").count(), 1, "{text}");
    let inner = lower(
        "index=a [ search (earliest=-3h) | table b ]",
        &Context::default(),
    )
    .unwrap();
    let text = inner.module.write();
    assert_eq!(text.matches("\"box\":\"latest\"").count(), 1, "{text}");
}

/// A subsearch whose columns are not all known may set the window too (measured, also with no
/// term written beside it), so the window is a box. One that returns other fields leaves it.
#[test]
fn a_window_that_a_subsearch_may_replace_is_a_box() {
    let boxed = |query: &str| {
        let lowered = lower(query, &Context::default()).unwrap();
        assert!(lowered.gave_up.is_none(), "{query}");
        lowered.module.write().contains("\"box\":\"earliest\"")
    };
    for inner in [
        "| makeresults | eval earliest=\"-3h\" | return earliest",
        "| makeresults | eval earliest=\"-3h\" | return 1 earliest",
        "| makeresults | eval earliest=\"-3h\" | table earliest | format",
        "| makeresults | eval search=\"earliest=-3h\" | table search",
        "| makeresults | eval query=\"earliest=-3h\" | table query",
        "| makeresults | eval x=\"earliest=-3h\" | return $x",
        "| makeresults | eval x=\"-3h\" | return earliest=x",
    ] {
        let query = format!("index=a earliest=-1h [ {inner} ]");
        assert!(boxed(&query), "{query}");
        let alone = format!("index=a [ {inner} ]");
        assert!(boxed(&alone), "{alone}");
    }
    assert!(boxed("index=a [ search index=b | return $x ]"));
    for query in [
        "index=a earliest=-1h [ search index=b | return 5 src ]",
        "index=a earliest=-1h [ search index=b | return src, dest ]",
        "index=a earliest=-1h [ search index=b | table src ]",
        "index=a [ search index=b | return 5 src ]",
    ] {
        assert!(!boxed(query), "{query}");
    }
}

/// Splunk refuses a whole number with white space behind it (`Invalid value "1 " for time term
/// 'earliest'`), and reads other values with white space behind as they are without (measured). So
/// the first is asked of Splunk, and the others are read.
#[test]
fn a_whole_number_with_white_space_behind_is_no_time() {
    let window = |query: &str| {
        let lowered = lower(query, &Context::default()).unwrap();
        assert!(lowered.gave_up.is_none(), "{query}");
        let module: serde_json::Value = serde_json::from_str(&lowered.module.write()).unwrap();
        let mut node = &module["plans"]["main"];
        while node["node"] != "source" {
            node = &node["input"];
        }
        node["window"].to_string()
    };
    for query in [
        "index=a earliest=\"1 \"",
        "index=a earliest=\"7 \"",
        "index=a earliest=\"0 \"",
        "index=a latest=\"0 \"",
        "| tstats count where index=a earliest=\"1 \"",
    ] {
        let said = window(query);
        assert!(said.contains("\"box\""), "{query}: {said}");
    }
    for query in [
        "index=a earliest=\"1\"",
        "index=a earliest=\"-1h \"",
        "index=a earliest=\"-3600 \"",
        "index=a latest=\"@d-1h \"",
    ] {
        let said = window(query);
        assert!(!said.contains("\"box\""), "{query}: {said}");
    }
}

/// Splunk refuses a start after its end and a time that it does not hold, and the run stops. The
/// module says so only where it can happen: a window that goes back, with its start before its end,
/// has nothing that stops.
#[test]
fn a_window_stops_only_where_splunk_may_refuse_it() {
    let module = |query: &str| {
        let lowered = lower(query, &Context::default()).unwrap();
        assert!(lowered.gave_up.is_none(), "{query}");
        lowered.module.write()
    };
    for query in [
        "index=a",
        "index=a earliest=-1h",
        "index=a earliest=-60m@m latest=now",
        "index=a earliest=-2h latest=-1h",
        "index=a earliest=-65m@m latest=-5m@m",
        "index=a earliest=-7d@d latest=@d",
        "index=a earliest=-3600 latest=-60",
        "index=a earliest=0 latest=-1h",
        "index=a earliest=1 latest=now",
        "index=a earliest=1 latest=-1h",
        "index=a earliest=1700000000 latest=1700003600",
        "index=a _index_earliest=-15m",
        "index=a latest=@d",
        "index=a latest=@d-5900d",
        "| tstats count where index=a earliest=1700000000",
        // What an older word asks for is Splunk's to say, also with a number that is no time.
        "index=a hoursago=99999999999999999999",
    ] {
        let said = module(query);
        assert!(!said.contains("\"past\":\"fail\""), "{query}: {said}");
    }
    let always = "\"where\":{\"lit\":true}";
    for query in [
        "index=a earliest=-1h latest=-2h",
        "index=a earliest=1700003600 latest=1700000000",
        "index=a earliest=\"now \"",
        "index=a earliest=2147483648",
        "index=a earliest=99999999999999999999",
        "index=a earliest=-9999999999h",
        "index=a earliest=-1h _index_latest=\"1 \"",
        "index=a hoursago=2 latest=\"@h \"",
    ] {
        let said = module(query);
        assert!(said.contains(always), "{query}: {said}");
    }
    for query in [
        "index=a latest=+1h",
        "index=a earliest=-1d@d latest=@d",
        "index=a latest=@d-6300d",
        "index=a earliest=-18000d",
        // Seconds are read modulo 2^32: this is 38 years, which is no length out of reach.
        "index=a earliest=-99999999999s",
        "index=a earliest=1700000000",
        "index=a earliest=-1h latest=1700000000",
    ] {
        let said = module(query);
        let may = said.contains("\"past\":\"fail\"") && !said.contains(always);
        assert!(may, "{query}: {said}");
    }
}

/// What only Splunk can say of a word of the window, elsewhere than among the terms that set it.
#[test]
fn a_word_of_the_window_is_never_a_field() {
    for query in [
        "index=a (x=1 OR hoursago=2)",
        "index=a NOT earliest IN (-1h)",
        "| tstats count where index=a _index_earliest!=-1h",
        "index=a | search hoursago=2",
        "index=a [ search index=b | table earliest latest ]",
    ] {
        let lowered = lower(query, &Context::default()).unwrap();
        assert!(lowered.gave_up.is_none(), "{query}");
        let text = lowered.module.write();
        assert!(text.contains("\"box\""), "{query}: {text}");
        assert!(!text.contains("\"scalar\""), "{query}: {text}");
        for word in ["hoursago", "earliest", "_index_earliest"] {
            assert!(
                !text.contains(&format!("\"field\":\"{word}\"")),
                "{query}: {text}"
            );
        }
    }
}

/// A `rename` whose pairs meet in a way that was not measured, or that goes by which columns have a
/// value, is a box; what does not meet, or works as it is written, is none.
#[test]
fn a_rename_whose_pairs_meet_otherwise_is_a_box() {
    let boxed = |query: &str| {
        let lowered = lower(query, &Context::default()).unwrap();
        assert!(lowered.gave_up.is_none(), "{query}");
        lowered.module.write().contains("\"box\":\"rename\"")
    };
    let made = "| makeresults | eval a=1, b=2, c=3, d=4";
    for query in [
        "index=a | rename b as c, a as b".to_owned(),
        "index=a | rename a as t, b as a, t as b".to_owned(),
        format!("{made} | rename b as c, a as b"),
        format!("{made} | rename b as t, a as b, t as a"),
        format!("{made} | rename c as d, b as c, a as b"),
        format!("{made} | rename a as d, b as a, d as b"),
        format!("{made} | rename b as c, a as b, c as d"),
    ] {
        assert!(boxed(&query), "{query}");
    }
    for query in [
        "index=a | rename a as c, b as a",
        "index=a | rename a as b, b as c, c as d",
        "index=a | rename a as b, b as a",
        "index=a | rename a as x, b as y, c as z",
        "| makeresults | eval b=1 | rename b as c, a as b",
        "| makeresults | eval a=1 | rename b as c, a as b",
    ] {
        assert!(!boxed(query), "{query}");
    }
}

/// Splunk's `sed` starts again on the rest of the text after each match: with `g`, and only with it,
/// what looks back is a box, and so is what may match nothing where that changes the text.
#[test]
fn a_sed_that_goes_on_otherwise_is_a_box() {
    let boxed = |sed: &str| {
        let query = format!("index=a | rex field=x mode=sed \"{sed}\"");
        let lowered = lower(&query, &Context::default()).unwrap();
        lowered.module.write().contains("\"box\":\"rex\"")
    };
    let nested = format!("s/{}a{}/-/g", "(".repeat(300), ")".repeat(300));
    let long = format!("s/{}/-/g", "a".repeat(3000));
    for sed in [
        "s/x*/-/g",
        "s/x?$/-/g",
        "s/(a|b*)/-/g",
        "s/(a|)b{0,2}/-/g",
        "s/(?:a?)[b]*/-/g",
        "s/(?=c)/-/g",
        "s/$/-/g",
        "s/[[:space:]]*/-/g",
        "s/[[z]|q*|]/-/g",
        "s/[[:alpha:][z]|q*|]/-/g",
        "s/[a&&z]|x*/-/g",
        "s/[z~~z]|x*/-/g",
        "s/[^\\s\\S]|x*/-/g",
        "s/\\p{L}*/-/g",
        "s/(?x) x* #c/-/g",
        "s/a*?//g",
        "s/|a//g",
        "s/^(a?|ab)//g",
        "s/(?m)^a/-/g",
        "s/\\Aa/-/g",
        "s/(a)?\\1/-/g",
        "s/(?i)a*/-/g",
        "s/\\bfoo/-/g",
        "s/(?<=b)a/-/g",
        nested.as_str(),
        long.as_str(),
    ] {
        assert!(boxed(sed), "{sed}");
    }
    for sed in [
        "s/x*/-/",
        "s/\\bfoo/-/",
        "s/^/-/g",
        "s/^ +| +$//g",
        "s/x*y/-/g",
        "s/\\s*$//g",
        "s/^\\s*/-/g",
        "s/[0-9]*//g",
        "s/\\<b\\>/-/g",
        "s/[[:alpha:]_-]+/-/g",
        "s/(a|b*)//g",
        "s/\\\\\\\\bin/-/g",
        "s/(\\d)(?=(\\d{3})+$)/\\1,/g",
        "s/(a|b)c?/-/g",
        "s/(?:a)[]*]/-/g",
        "s/[^]a]{2,}?/-/g",
        "s/(?<n>a)+/-/g",
        "s/(?i)a/-/g",
        "s/\\d{1,3}/-/g",
    ] {
        assert!(!boxed(sed), "{sed}");
    }
}

/// `_indextime` is the time an event was indexed until a stage sets it or takes it away, and never in
/// rows that are no events.
#[test]
fn an_indextime_that_is_no_longer_the_events_own_is_a_column() {
    let arrived = |query: &str| {
        let lowered = lower(query, &Context::default()).unwrap();
        assert!(lowered.gave_up.is_none(), "{query}");
        lowered.module.write().contains("\"field\":\"$arrived\"")
    };
    for query in [
        "index=a | eval _indextime=5 | spath | where _indextime=5",
        "index=a | fields - _indextime | spath | where _indextime=5",
        "index=a | fields - _indextime | transaction h | where _indextime=5",
        "index=a | fields - _indextime | join type=left h [ search index=b | fields h, x ] | where _indextime=5",
        "| inputlookup t where _indextime=5",
        "| inputlookup t | where _indextime=5",
    ] {
        assert!(!arrived(query), "{query}");
    }
    for query in [
        "index=a | where _indextime=5",
        "index=a | spath | where _indextime=5",
        "index=a | join type=left h [ search index=b | fields h, x ] | where _indextime=5",
        "index=a | append [ search index=b ] | where _indextime=5",
        "index=a | append [ makeresults ] | where _indextime=5",
        "index=a | append [ makeresults | eval _indextime=4 ] | where _indextime=5",
    ] {
        assert!(arrived(query), "{query}");
    }
}

/// The last node of a search's module.
fn last_node(search: &str) -> serde_json::Value {
    let lowered = lower(search, &Context::default()).unwrap_or_else(|e| panic!("{search}: {e}"));
    let mut module: serde_json::Value =
        serde_json::from_str(&lowered.module.write()).unwrap_or_else(|e| panic!("{search}: {e}"));
    module["plans"]["main"].take()
}

/// The columns a node sets, as written.
fn set_by(node: &serde_json::Value) -> Vec<&str> {
    let set = node["set"].as_array().into_iter().flatten();
    set.filter_map(|one| one[0].as_str()).collect()
}

/// A join keeps what is known of the left rows' columns, so `_time` is still
/// compared as a time, by its seconds.
#[test]
fn a_join_keeps_the_time_a_time() {
    let search = "index=a | table _time host | join a [ search index=b ] | where _time>0";
    let last = last_node(search);
    let compared = &last["where"]["test"];
    assert_eq!(compared["call"], "cast", "{last}");
    assert_eq!(compared["args"][0]["field"], "_time", "{last}");
    assert_eq!(compared["unit"], "1s", "{last}");
}

/// The rows of two searches have the columns of both, so `fillnull` fills
/// each of them.
#[test]
fn an_append_has_every_column_of_both_searches() {
    let search = "index=a | rare user | append [ | makeresults | eval c=2 ] | fillnull";
    let last = last_node(search);
    assert_eq!(set_by(&last), ["_time", "c", "count", "percent", "user"]);
}

/// `count` is a column of what `top` gives, so `fillnull` fills it too.
#[test]
fn a_fillnull_after_top_fills_the_count() {
    let last = last_node("index=a | top host | fillnull");
    assert_eq!(set_by(&last), ["count", "host", "percent"]);
}

/// `table` keeps `_time` a time, so `fillnull` writes it as its seconds.
#[test]
fn a_table_keeps_the_time_a_time() {
    let last = last_node("index=a | table _time host | fillnull");
    let time = &last["set"][0];
    assert_eq!(time[0], "_time", "{last}");
    assert_eq!(time[1]["args"][0]["unit"], "1s", "{last}");
}

fn levels(of: &serde_json::Value) -> usize {
    match of {
        serde_json::Value::Array(all) => 1 + all.iter().map(levels).max().unwrap_or(0),
        serde_json::Value::Object(all) => 1 + all.values().map(levels).max().unwrap_or(0),
        _ => 0,
    }
}

/// `opentide-mir` reads 64 levels. A long search stays under them, by plans
/// of their own for its stages and a box for an expression that nests more.
#[test]
fn a_long_search_nests_little() {
    let of = |join: &str, one: fn(usize) -> String| (0..70).map(one).collect::<Vec<_>>().join(join);
    for search in [
        format!("index=main | eval x={}", of("+", |i| format!("f{i}"))),
        format!("index=main | eval x={}", of(".", |i| format!("f{i}"))),
        format!("index=main | eval {}", of(", ", |i| format!("x=x+{i}"))),
        format!("index=main {}", of(" ", |i| format!("| eval x=x+{i}"))),
        format!("index=main | where {}", of(" XOR ", |i| format!("f{i}=1"))),
        format!("index=main | where {}", of(" OR ", |i| format!("f{i}=1"))),
        format!(
            "index=main | eval x={}f{}",
            "lower(".repeat(50),
            ")".repeat(50)
        ),
    ] {
        let lowered = lower(&search, &Context::default()).unwrap();
        assert_eq!(lowered.gave_up, None, "{search}");
        let module = serde_json::from_str(&lowered.module.write()).unwrap();
        assert!(
            levels(&module) <= 64,
            "{} levels: {search}",
            levels(&module)
        );
    }
}

/// Without the user's zone, where a day begins is open.
#[test]
fn a_zone_nobody_gave_is_open() {
    let search = "index=main | bin _time span=1d | stats count by _time";
    let of = |zone| {
        let context = Context { macros: None, zone };
        lower(search, &context).unwrap().module.write()
    };
    assert!(of(None).contains("spl:zone"), "{}", of(None));
    assert!(!of(Some("Europe/Paris")).contains("spl:zone"));
}

/// The text of the search that each test of a module is at, and that each
/// macro it comes from is called by.
fn places(search: &str, of: &serde_json::Value, found: &mut Vec<String>) {
    let text = |at: &serde_json::Value| {
        let byte = |n: usize| usize::try_from(at[n].as_u64().unwrap_or_default()).unwrap_or(0);
        search.get(byte(0)..byte(1)).unwrap_or("?").to_owned()
    };
    // A test the lowering adds of its own is nowhere.
    if let Some(field) = of["test"]["field"].as_str()
        && of["at"].is_array()
    {
        let mut one = format!("{field}: {}", text(&of["at"]));
        for via in of["via"].as_array().into_iter().flatten() {
            let name = via["name"].as_str().unwrap_or_default();
            one = format!("{one} <{name} {}>", text(&via["at"]));
        }
        found.push(one);
    }
    match of {
        serde_json::Value::Array(all) => all.iter().for_each(|one| places(search, one, found)),
        serde_json::Value::Object(all) => all.values().for_each(|one| places(search, one, found)),
        _ => {}
    }
}

/// A part of a macro's definition is at the call. What the answer does not read
/// there is not said to be left out: the call has parts that are not.
#[test]
fn a_call_of_a_macro_is_not_left_out_for_an_argument_that_is() {
    let workspace = MacroWorkspace {
        macros: vec![defined(
            "m",
            &["x"],
            r#"if(cidrmatch("10",$x$) OR (a=1 AND c=2),1,2)"#,
        )]
        .into(),
        ..MacroWorkspace::default()
    };
    let tenant = Tenant {
        name: "one".to_owned(),
        app: "search".to_owned(),
    };
    let macros = Some(Macros {
        workspace: &workspace,
        tenant: &tenant,
        catalogue: &|_| Vec::new(),
    });
    let search = "index=a | eval y=`m(ip)`";
    let lowered = lower(search, &Context { macros, zone: None }).unwrap();
    assert_eq!(lowered.gave_up, None);
    assert_eq!(lowered.left_out, []);
    let module = lowered.module.write();
    assert!(module.contains(r#""field":"c""#), "{module}");
}

/// A part of the search as written is at its own bytes, and a part of a macro's
/// definition at the outermost call, whatever calls stand around it.
#[test]
fn a_part_is_where_the_search_writes_it() {
    let workspace = MacroWorkspace {
        macros: vec![
            defined("a", &[], "x=1"),
            defined("none", &[], ""),
            defined("outer", &[], "`inner` z=2"),
            defined("inner", &[], "y=1"),
            defined("field", &[], "u="),
            defined("tail", &[], "| where t=5"),
        ]
        .into(),
        ..MacroWorkspace::default()
    };
    let tenant = Tenant {
        name: "one".to_owned(),
        app: "search".to_owned(),
    };
    let found = |search: &str| {
        let macros = Some(Macros {
            workspace: &workspace,
            tenant: &tenant,
            catalogue: &|_| Vec::new(),
        });
        let lowered = lower(search, &Context { macros, zone: None })
            .unwrap_or_else(|e| panic!("{search}: {e}"));
        assert_eq!(lowered.gave_up, None, "{search}");
        let module = serde_json::from_str(&lowered.module.write()).unwrap();
        let mut found = Vec::new();
        places(search, &module, &mut found);
        found
    };
    for (search, expected) in [
        (
            "é=\"α β\" `a` ü=2",
            &["é: é=\"α β\"", "x: `a` <a `a`>", "ü: ü=2"][..],
        ),
        // A call that writes nothing is no part of what stands before it.
        ("`a``none` k=2", &["x: `a` <a `a`>", "k: k=2"]),
        ("k=2`none` m=3", &["k: k=2", "m: m=3"]),
        ("`none``a`", &["x: `a` <a `a`>"]),
        (
            "`outer` k=2",
            &[
                "y: `outer` <outer `outer`> <inner `outer`>",
                "z: `outer` <outer `outer`>",
                "k: k=2",
            ],
        ),
        // A part that ends one byte after a macro's text.
        ("`field`7 k=2", &["u: `field`7", "k: k=2"]),
        // A stage that ends where a call begins.
        (
            "index=é`tail`",
            &["index: index=é", "t: `tail` <tail `tail`>"],
        ),
        (
            "k=2 [ search `a` | fields x ] m=3",
            &["k: k=2", "m: m=3", "x: `a` <a `a`>"],
        ),
    ] {
        assert_eq!(found(search), expected, "{search}");
    }
}

/// A macro that stands for the list of `IN` may name any values, so the test is
/// a box, under `NOT` too.
#[test]
fn a_macro_for_the_list_of_in_is_a_box() {
    for search in [
        "index=main | where x IN `nobody`",
        "index=main | where NOT x IN `nobody`",
        "index=main | where x IN `nobody(1)`",
        "index=main | eval y=if(x IN `nobody`, 1, 2)",
        "index=main | eval y=mvfilter(x IN `nobody`)",
    ] {
        let lowered = lower(search, &Context::default()).unwrap();
        assert_eq!(lowered.gave_up, None, "{search}");
        let module = lowered.module.write();
        assert!(module.contains("`nobody`"), "{search}: {module}");
        assert!(module.contains("\"unresolved\""), "{search}: {module}");
        assert!(!module.contains("\"values\":[]"), "{search}: {module}");
    }
    let empty = lower("index=main | where x IN ()", &Context::default()).unwrap();
    assert!(!empty.module.write().contains("\"box\""));
}

/// Two macros where `stats` wants functions are not one function asked for twice.
#[test]
fn two_macros_of_stats_are_not_the_same_function() {
    let lowered = lower("index=main | stats `a` `b` count", &Context::default()).unwrap();
    assert_eq!(lowered.gave_up, None);
    let left_out = format!("{:?}", lowered.left_out);
    assert!(!left_out.contains("same function"), "{left_out}");
    let module = lowered.module.write();
    assert!(module.contains("`b`"), "{module}");
}

/// A search nested in a comparison whose field has a wildcard stays in the box.
#[test]
fn a_search_beside_a_field_with_a_wildcard_is_kept() {
    for search in [
        "index=main a*=[ search b | return a ]",
        "index=main NOT a*=[ search b | return a ]",
        "index=main a*=[ search NOT b | return a ]",
        "index=main a* IN ([ search b | return a ], c)",
        "index=main a*=TERM(b)",
    ] {
        let lowered =
            lower(search, &Context::default()).unwrap_or_else(|e| panic!("{search}: {e}"));
        assert_eq!(lowered.gave_up, None, "{search}");
        let module = lowered.module.write();
        assert!(
            module.contains("\"unsupported\"") || module.contains("\"unresolved\""),
            "{search}"
        );
    }
}

/// Splunk takes `multisearch` after some stages and refuses it after others, so a
/// box stands for it there.
#[test]
fn a_multisearch_that_is_not_first_is_a_box() {
    for search in [
        "index=main | multisearch [ search a ] [ search b ]",
        "| makeresults | multisearch [ search a ] [ search b ]",
        "| inputlookup t | multisearch [ search a ] [ search b ]",
        "index=main | multisearch [ search NOT a ] [ search b c ] | where x=1",
        "index=main | multisearch [ search a [ search b | return c ] ] [ search d | eval e=1 ]",
        "index=main | multisearch [ multisearch [ search a ] [ search b ] ] [ search d ]",
    ] {
        let lowered =
            lower(search, &Context::default()).unwrap_or_else(|e| panic!("{search}: {e}"));
        assert_eq!(lowered.gave_up, None, "{search}");
        let module = lowered.module.write();
        assert!(module.contains("\"multisearch\""), "{search}: {module}");
    }
}

/// A parenthesis that touches a name is part of it: `join sum(x)` joins on the column of that
/// name.
#[test]
fn a_join_by_a_column_named_like_a_call() {
    let last = last_node("index=a | join sum(x) [ search index=b ]");
    assert_eq!(last["node"], "join", "{last}");
    let keys = &last["on"].as_array().unwrap()[0];
    for side in [&keys[0], &keys[1]] {
        assert_eq!(side["args"][0]["args"][0]["field"], "sum(x)", "{last}");
    }
}

/// A macro or a subsearch may stand for any name, so what a command does is not known where one
/// stands for a field, a table or a new name: the command is a box.
#[test]
fn a_macro_or_a_subsearch_for_a_name_is_a_box() {
    for (search, command) in [
        ("index=a | join h `m` [ search index=b ]", "join"),
        ("index=a | lookup t k as `m` OUTPUT v", "lookup"),
        ("index=a | lookup t k OUTPUT v as `m`", "lookup"),
        ("index=a | lookup t k [ search b ] OUTPUT v", "lookup"),
        ("index=a | convert ctime(`m`)", "convert"),
        ("index=a | convert ctime(a) as `m`", "convert"),
    ] {
        let last = last_node(search);
        assert_eq!(last["node"], "box", "{search}: {last}");
        assert_eq!(last["box"], command, "{search}: {last}");
    }
}

/// `count()` is `count(*)` to Splunk, a column for each field, and never `count`.
#[test]
fn a_function_with_nothing_in_its_parentheses_is_not_the_one_without() {
    let module = |query: &str| lower(query, &Context::default()).unwrap().module.write();
    for query in [
        "index=main | stats count()",
        "index=main | stats count() as c",
        "index=main | stats count, count()",
        "index=main | stats count(), count",
    ] {
        let of = module(query);
        assert!(of.contains(r#""box":"stats""#), "{query}: {of}");
    }
    let of = module("index=main | stats count");
    assert!(!of.contains(r#""box""#), "{of}");
}

/// Splunk reads the rows before one as they were written where a `streamstats` says `current=f`:
/// of 1 to 5, `sum(n) as n` is 1, 1, 2, 4, 8, which no window gives.
#[test]
fn a_streamstats_that_reads_what_it_writes_is_a_box() {
    let boxed = |stage: &str| {
        let query = format!("index=a | streamstats {stage}");
        let lowered = lower(&query, &Context::default()).unwrap();
        lowered.module.write().contains("\"unsupported\"")
    };
    for stage in [
        "current=f sum(n) as n",
        "current=f count as n sum(n) as s",
        "current=f sum(n) as s count as n",
        "current=f window=2 sum(k) as n sum(n) as k",
        "current=f window=2 global=f sum(n) as n by u",
        "current=f sum(eval(n*2)) as n",
        "current=f count(eval(n>2)) as n",
        "current=f sumsq(n) as n",
    ] {
        assert!(boxed(stage), "{stage}");
    }
    for stage in [
        "sum(n) as n",
        "count as n sum(n) as s",
        "current=f sum(n) as s",
        "current=f sum(k) as n",
        "current=f sum(n)",
        "current=f sum(eval(n*2)) as s",
        "current=f count(eval(n>2)) as c",
        "current=f window=2 global=f sum(n) as s by u",
        // Of a function of a field asked for twice, the last column alone is there.
        "current=f sum(n) as n sum(n) as s",
    ] {
        assert!(!boxed(stage), "{stage}");
    }
}

/// `makemv` of a list that an earlier command put together with something else
/// than a line feed cuts other values than the list's, so it is a box.
#[test]
fn makemv_of_a_joined_list_is_a_box() {
    let boxed = |query: &str| {
        let lowered = lower(query, &Context::default()).unwrap();
        lowered.module.write().contains("\"unsupported\"")
    };
    for query in [
        "index=a | stats values(x) as x by h | makemv delim=\",\" x",
        "index=a | eventstats list(x) as x by h | makemv x",
        "index=a | makemv delim=\",\" x | rename x as y | makemv y",
        "index=a | makemv delim=\",\" x | table x | makemv x",
    ] {
        assert!(boxed(query), "{query}");
    }
    for query in [
        "index=a | makemv delim=\",\" x",
        "index=a | makemv delim=\",\" x | eval x=x | makemv x",
        "index=a | stats values(x) as x by h | makemv delim=\",\" y",
    ] {
        assert!(!boxed(query), "{query}");
    }
}

/// A `lookup` by the name of a definition is Splunk's to answer, since how it matches is in
/// `transforms.conf`. It gives a row for each, in their order, and sets what it puts out (#6283).
#[test]
fn a_lookup_by_a_definition_is_a_box() {
    let boxed = |of: &serde_json::Value| of.to_string().contains(r#""box":"lookup""#);
    let file = last_node("index=a | lookup users.csv user OUTPUT dept");
    assert!(!boxed(&file), "{file}");
    let named = last_node("index=a | lookup users user OUTPUT dept AS d");
    assert!(boxed(&named), "{named}");
    assert_eq!(named["sets"], serde_json::json!(["d"]), "{named}");
    // `head` goes by the keys of the `sort` before it, as it does behind no `lookup`.
    let kept = last_node("index=a | sort 0 _time | lookup users user OUTPUT dept | head 1");
    let bare = last_node("index=a | sort 0 _time | head 1");
    assert!(bare["order"].is_array(), "{bare}");
    assert_eq!(kept["order"], bare["order"], "{kept}");
}
