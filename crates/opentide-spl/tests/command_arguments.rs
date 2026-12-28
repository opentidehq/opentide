//! The arguments Splunk refuses against its own answers (#5109).

#![expect(
    clippy::expect_used,
    reason = "test helpers outside #[test] functions: a panic fails the test"
)]

use opentide_spl::analyze;

/// What `spl_command_arguments` says about `query`, with the text it marks.
fn found(query: &str) -> Vec<(String, String)> {
    analyze(query)
        .diagnostics
        .into_iter()
        .filter(|d| d.code == "spl_command_arguments")
        .map(|d| {
            let at = |c: u32| usize::try_from(c).expect("a small query");
            let marked = query
                .get(at(d.range.start.character)..at(d.range.end.character))
                .expect("a range of the query");
            let message = d
                .message
                .strip_prefix("Splunk refuses this: ")
                .expect("the prefix");
            (message.to_owned(), marked.to_owned())
        })
        .collect()
}

fn refused(query: &str) -> bool {
    analyze(query)
        .diagnostics
        .iter()
        .any(|d| d.severity == opentide_core::Severity::Error)
}

/// Searches with random arguments, each with Splunk's answer.
#[test]
fn we_refuse_what_splunk_refuses() {
    let measured = include_str!("data/command_arguments.txt");
    let (mut taken, mut not) = (0, 0);
    let mut wrong = Vec::new();
    for line in measured.lines().filter(|l| !l.starts_with('#')) {
        let (answer, query) = line.split_once(' ').expect("an answer and a query");
        let refuses = answer == "-";
        *if refuses { &mut not } else { &mut taken } += 1;
        if refused(query) != refuses {
            wrong.push(line);
        }
    }
    assert!(wrong.is_empty(), "Splunk answers otherwise: {wrong:#?}");
    assert!(taken > 200 && not > 200, "{taken} taken, {not} refused");
}

/// One row a rule: the search and the message.
#[test]
#[expect(clippy::too_many_lines, reason = "one row a rule")]
fn each_refusal_says_why() {
    let rows = [
        (
            r#"| stats count a"#,
            r#"`stats` takes aggregates here, and `a` is none; to group by a field, write `by` before it"#,
        ),
        (
            r#"| stats count over a"#,
            r#"`over` belongs to `chart`; group `stats` with `by`"#,
        ),
        (
            r#"| stats foo(a)"#,
            r#"`foo` is not an aggregate of `stats`"#,
        ),
        (
            r#"| stats as b"#,
            r#"`as` must follow an aggregate of `stats`"#,
        ),
        (
            r#"| stats count(a) as x sum(a) as x"#,
            r#"two results of `stats` have the name `x`"#,
        ),
        (
            r#"| stats count count"#,
            r#"two results of `stats` have the name `count`"#,
        ),
        (
            r#"| stats count as a by a"#,
            r#"the result `a` has the name of the field `a` that the command groups by; give it another name with `as`"#,
        ),
        (
            r#"| stats count by a b a"#,
            r#"`stats` groups by `a` twice"#,
        ),
        (
            r#"| stats count by a span=1h"#,
            r#"`stats` takes no option `span` here; cut the time into spans first, with `bin _time span=...`"#,
        ),
        (
            r#"| stats foo=1 count"#,
            r#"`stats` takes no option `foo` here"#,
        ),
        (
            r#"| stats allnum=x count"#,
            r#"`allnum` must be true or false, not `x`"#,
        ),
        (
            r#"| stats limit=x count"#,
            r#"`limit` must be a whole number from 0, not `x`"#,
        ),
        (
            r#"| stats count as by a"#,
            r#"`count` has no name after `as`"#,
        ),
        (
            r#"| stats count as """#,
            r#"`stats` cannot give an aggregate an empty name"#,
        ),
        (
            r#"| stats sum(x*) as y"#,
            r#"`sum(x*)` and its new name `y` must have as many wildcards (`*`)"#,
        ),
        (
            r#"| stats count() as y"#,
            r#"`count()` is of every field (`*`), and `y` is one name"#,
        ),
        (
            r#"| stats sum (a)"#,
            r#"write `sum(a)` with no space before the `(`"#,
        ),
        (
            r#"| stats sum(a)as b"#,
            r#"write a space between `sum(a)` and `as`"#,
        ),
        (
            r#"| stats count(eval(a=1))"#,
            r#"`count(eval(a=1))` needs a name: `count(eval(a=1)) as ...`"#,
        ),
        (
            r#"| stats perc(a)"#,
            r#"`perc` is no percentile: write a number from 0 up to 100 after `perc` or `p`, as in `perc95`"#,
        ),
        (
            r#"| stats p100(a)"#,
            r#"`p100` is no percentile: write a number from 0 up to 100 after `perc` or `p`, as in `perc95`"#,
        ),
        (
            r#"| stats per_day(a)"#,
            r#"`per_day` is an aggregate of `timechart` only"#,
        ),
        (
            r#"| stats all(a) as x"#,
            r#"`all` is several aggregates, which one name cannot stand for"#,
        ),
        (
            r#"| stats sparkline(values(a))"#,
            r#"`sparkline` cannot draw `values`; it takes an aggregate such as `sparkline(sum(field))`"#,
        ),
        (
            r#"| streamstats window=x count"#,
            r#"`window` must be a whole number from 0, not `x`"#,
        ),
        (
            r#"| chart by a"#,
            r#"`chart` needs an aggregate before `by` (`chart count by host`)"#,
        ),
        (
            r#"| chart sum"#,
            r#"`sum` needs a field in `chart`: `sum(field)`"#,
        ),
        (
            r#"| chart count()"#,
            r#"`chart` does not take `count()`; write `count`"#,
        ),
        (
            r#"| chart sum()"#,
            r#"`sum` needs a field in `chart`: `sum(field)`"#,
        ),
        (
            r#"| chart sum(a) as x sum(a) as y"#,
            r#"`chart` computes an aggregate once, and this one has two names: `x` and `y`"#,
        ),
        (
            r#"| chart count span=5 by a"#,
            r#"`chart` takes no option `span` here; write it after the field that `by` names"#,
        ),
        (
            r#"| chart count over a by b c"#,
            r#"`chart` groups by two fields at most, and `c` is one more"#,
        ),
        (
            r#"| timechart count by a b"#,
            r#"`timechart` groups by `_time` and one field, and `b` is one more"#,
        ),
        (
            r#"| timechart count by _time"#,
            r#"`timechart` already groups by `_time`"#,
        ),
        (
            r#"| timechart count(eval(a=1)) eval(sum(a)/2) as x"#,
            r#"`count(eval(a=1))` needs a name: `count(eval(a=1)) as ...`"#,
        ),
        (
            r#"| tstats sum"#,
            r#"`sum` needs a field in `tstats`: `sum(field)`"#,
        ),
        (
            r#"| tstats count()"#,
            r#"`tstats` does not take `count()`; write `count`"#,
        ),
        (
            r#"| tstats count(a*)"#,
            r#"`tstats` takes no wildcard in an aggregate"#,
        ),
        (
            r#"| tstats count as "x*""#,
            r#"`tstats` takes no wildcard in an aggregate's name"#,
        ),
        (
            r#"| tstats list(a)"#,
            r#"`list` is not an aggregate of `tstats`"#,
        ),
        (
            r#"| tstats dc(_time)"#,
            r#"`tstats` cannot compute `dc(_time)`: of `_time` it takes `count`, `min`, `max`, `range`, `earliest` and `latest`"#,
        ),
        (
            r#"| tstats count(eval(a=1)) as x"#,
            r#"`tstats` takes no `eval(...)`: it reads indexed fields only"#,
        ),
        (r#"| dedup a a"#, r#"`dedup` has the field `a` twice"#),
        (
            r#"| dedup 0 a"#,
            r#"`dedup 0` keeps nothing: the number must be 1 or more"#,
        ),
        (
            r#"| dedup a keepevents=on"#,
            r#"`keepevents` must be true or false, not `on`"#,
        ),
        (
            r#"| rename x* as a"#,
            r#"`x*` and its new name `a` must have as many wildcards (`*`)"#,
        ),
        (
            r#"| rename "" as a"#,
            r#"`rename` takes no empty field name"#,
        ),
        (
            r#"| rename 'a b' as c"#,
            r#"`rename` reads `'a b'` as several names; write it in double quotes"#,
        ),
        (
            r#"| sort limit=x a"#,
            r#"`limit` must be a whole number from 0, not `x`"#,
        ),
        (
            r#"| head 0"#,
            r#"`head 0` is no number of results: write a whole number from 1"#,
        ),
        (
            r#"| head limit=0"#,
            r#"`limit` must be a whole number from 1, not `0`"#,
        ),
        (
            r#"| head 5 limit=5"#,
            r#"`head` has two numbers of results"#,
        ),
        (
            r#"| head null=x (a>1)"#,
            r#"`null` must be true or false, not `x`"#,
        ),
        (
            r#"| head a > 1"#,
            r#"write the condition of `head` in parentheses: `head (a > 1)`"#,
        ),
        (
            r#"| tail 1.5"#,
            r#"`tail 1.5` is no number of results: write a whole number from 1"#,
        ),
        (r#"| reverse a"#, r#"`reverse` takes no argument"#),
        (
            r#"| accum a b"#,
            r#"`accum` takes one field, and `b` is one argument too many"#,
        ),
        (r#"| accum a as"#, r#"`accum` has no name after `as`"#),
        (r#"| delta p=2"#, r#"`delta` needs a field"#),
        (
            r#"| delta a p=0"#,
            r#"`p` of `delta` must be a whole number from 1, not `0`"#,
        ),
        (
            r#"| delta a foo=1"#,
            r#"`delta` takes one field, and `foo=1` is one argument too many"#,
        ),
        (
            r#"| autoregress a p=3-1"#,
            r#"`p` of `autoregress` must be a whole number from 1, or a range such as `1-3`, not `3-1`"#,
        ),
        (
            r#"| autoregress a as b p=1-3"#,
            r#"`autoregress` names the fields of a range of `p` itself: leave out `as`"#,
        ),
    ];
    for (query, message) in rows {
        let found = found(query);
        assert_eq!(found.len(), 1, "{query}: {found:?}");
        assert_eq!(found[0].0, message, "{query}");
    }
}

#[test]
fn a_refusal_marks_its_argument() {
    for (query, marked) in [
        ("| stats count foo", "foo"),
        ("| stats count as x sum(a) as x by b", "sum(a) as x"),
        ("| stats sum(x*) as y", "y"),
        ("| stats count by a, b, a", "a"),
        ("| chart count span=5 by a", "span=5"),
        ("| tstats count(eval(a=1)) as x", "eval(a=1)"),
        ("| dedup a, b, a", "a"),
        ("| rename a as b, x* as y", "x* as y"),
        ("| head 0", "0"),
        ("| accum a as b c", "c"),
        ("| delta a p=0", "p=0"),
    ] {
        let found = found(query);
        assert_eq!(found.len(), 1, "{query}: {found:?}");
        assert_eq!(found[0].1, marked, "{query}");
    }
}

/// A macro may stand for any argument, and a template for any part of a name.
#[test]
fn what_is_not_known_is_not_reported() {
    for query in [
        "| stats `counts` by a",
        "| stats count `more`",
        "| stats $function$(a) as x",
        "| stats sum(x*) as $name$",
        "| stats sum($field$) as x*",
        "| stats allnum=$x$ count",
        "| stats allnum=`x` count",
        "| rename x* as $name$",
        "| foreach x* [ rename <<FIELD>>* as y ]",
        "| head limit=$n$",
        "| sort limit=`n` a",
        "| accum a `as_b`",
        "| accum a as `b`",
        "| accum $x$ $y$",
        "| delta a p=$n$",
        "| reverse `nothing`",
        "| mstats $f$(a) where index=b",
    ] {
        assert_eq!(found(query), [], "{query}");
    }
}

/// A field of `by` with the name of a result, or with the name an aggregate has before `as`.
#[test]
fn a_result_and_a_split_field_have_different_names() {
    for (query, wrong) in [
        ("| stats count by count", true),
        ("| stats count as a by count", true),
        ("| chart count as a by count", true),
        ("| eventstats count as a by count", false),
        ("| tstats count as a by count", false),
        ("| stats sum(b) as a by \"sum(b)\"", true),
        ("| stats c(b) as a by \"count(b)\"", true),
        ("| stats c(b) as a by \"c(b)\"", false),
        ("| stats p95(b) as a by \"p95(b)\"", false),
        ("| stats sparkline as a by sparkline", false),
        // Of every field: the results have names of their own.
        ("| stats sum by sum", false),
    ] {
        assert_eq!(found(query).len(), usize::from(wrong), "{query}");
    }
}

/// A comma before the number of results does not make it a field. With no field left, the parser
/// says it, so any error counts.
#[test]
fn a_number_after_a_comma_is_still_the_number_of_results() {
    for (query, wrong) in [
        ("| dedup , 2", true),
        ("| dedup , 2 a", false),
        ("| dedup , 2 2", false),
        ("| dedup , 0 a", true),
        ("| dedup a , 2 2", true),
        ("| dedup 2 , 2", false),
        ("| sort , 2", true),
        ("| sort , 2 a", false),
        ("| sort 2 , 2", false),
        ("| sort , -2", false),
    ] {
        assert_eq!(refused(query), wrong, "{query}");
    }
}

/// Splunk stops at a command's syntax error, and the next command is still checked.
#[test]
fn a_syntax_error_is_reported_alone() {
    for (query, more) in [
        ("| rename a as", 0),
        ("| rename a as | dedup b b", 1),
        ("| dedup b b | rename a as", 1),
    ] {
        assert_eq!(found(query).len(), more, "{query}");
        assert!(refused(query), "{query}");
    }
}

/// What the parser refused before, and Splunk takes.
#[test]
fn an_expression_is_an_argument_of_head_and_chart() {
    for query in [
        "| head (count > 5 AND a=1) null=t",
        "| head null=t (a=1)",
        "| head count>5 keeplast=t",
        "| head isnull(a)",
        "| tail limit=3",
        "| chart eval(avg(size)/max(delay)) as ratio by host",
        "| timechart span=1m eval(avg(cpu) * avg(mem)) by host",
        "| chart span=5 count over a by b",
        "| chart count bins=10 over a",
        "| chart avoidgaps=t convert_to_nums=f count by a",
        "| stats sparkline() as x",
        "| dedup a sortby -b keepevents=t",
        "| dedup a keepevents=1",
        "| dedup a keepevents=\"t\"",
        "| makemv dir delim=\",\"",
        "| rex user=\"(?<name>.*)\"",
        "| tojson auto(*)",
        "| stats force_prestats=t prestats_as_events=0 partition_fields=a reset_after_preview=t count",
        "| timechart count by a force_prestats=t prestats_as_events=0 partition_fields=a",
    ] {
        assert!(!refused(query), "{query}: {:?}", analyze(query).diagnostics);
    }
    // Splunk runs these, but not as what they say: `sort` leaves the order as it is, and `stats`
    // finds nothing.
    for query in ["| sort a*", "| sort 'a'", "| stats count by a*"] {
        assert!(refused(query), "{query}");
    }
    // The condition's types are checked, and so are an aggregate's.
    assert!(refused("| head len(a)"));
    assert!(refused("| stats count(eval(len(1))) as x"));
    assert!(!refused("| geostats sum(eval(\"s\" - 1)) as x"));
}

/// `rex`: a pattern with no named group, and a `sed` expression that is none.
#[test]
fn rex_needs_a_named_group_or_a_sed_command() {
    let no_group = "`rex` sets the fields that its pattern names, and this one names none: write a named group, `(?<field>...)`";
    for (query, why, marked) in [
        (r#"| rex "a(b)""#, no_group, r#""a(b)""#),
        (r#"| rex field=a "(?<=a)b""#, no_group, r#""(?<=a)b""#),
        (r#"| rex mode=SED "s/a/b/""#, no_group, r#""s/a/b/""#),
        (
            r#"| rex mode=sed "a/b/c/""#,
            "`rex mode=sed` takes `s/from/to/` and `y/abc/xyz/`, and `a/b/c/` starts as neither",
            r#""a/b/c/""#,
        ),
        (
            r#"| rex field=a mode=sed "s/a/b""#,
            "the `sed` command `s/a/b` does not end: write `s/from/to/`, with all three slashes",
            r#""s/a/b""#,
        ),
        (
            r#"| rex mode=sed "s/a/b/gi""#,
            "`rex mode=sed` takes `g` or a number from 1 after `s/from/to/`, not `gi`; write a second command after a space",
            r#""s/a/b/gi""#,
        ),
        (
            r#"| rex mode=sed "y/ab/c/""#,
            "`y` replaces each character with the one at the same place, so `ab` and `c` need the same length",
            r#""y/ab/c/""#,
        ),
        (
            r#"| rex mode=sed "s//b/""#,
            "the `sed` command `s` needs a pattern: write `s/from/to/`",
            r#""s//b/""#,
        ),
    ] {
        assert_eq!(
            found(query),
            [(why.to_owned(), marked.to_owned())],
            "{query}"
        );
    }
    for query in [
        r#"| rex "(?P<n>b)""#,
        r#"| rex "(?'n'b)""#,
        r#"| rex mode=sed "s/é/e/g y/ab/cd/ s|a|b|2""#,
        r#"| rex mode=sed "s/\/a/b/""#,
        r#"| rex mode=sed "$expression$""#,
        r#"| rex mode=$mode$ "s/a/b/""#,
        r#"| rex mode="sed" "s/a/b/""#,
        r#"| rex mode=`mode` "s/a/b/""#,
        r#"| rex "$pattern$""#,
    ] {
        assert!(found(query).is_empty(), "{query}: {:?}", found(query));
    }
}

/// The commands that read words, one row a rule.
#[test]
#[expect(clippy::too_many_lines, reason = "one row a rule")]
fn a_command_that_reads_words_says_why() {
    for (query, why, marked) in [
        (
            r#"| join type=right a [search b=1]"#,
            "`type` of `join` must be one of `inner`, `left`, `outer`, not `right`",
            "type=right",
        ),
        // What stands after a macro is known, and nothing is a macro in quotes.
        (
            r#"| join `m` type=bad a [search b=1]"#,
            "`type` of `join` must be one of `inner`, `left`, `outer`, not `bad`",
            "type=bad",
        ),
        (
            r#"| join type="`t`" a [search b=1]"#,
            "`type` of `join` must be one of `inner`, `left`, `outer`, not ``t``",
            "type=\"`t`\"",
        ),
        (
            r#"| spath path = a"#,
            "write an option with no space beside its `=`: `name=value`",
            "=",
        ),
        (
            r#"| append maxtime =5 [search b=1]"#,
            "write an option with no space beside its `=`: `name=value`",
            "maxtime",
        ),
        (
            r#"| tojson "str(a b)" "a b""#,
            "`tojson` has the field `a b` twice",
            "\"a b\"",
        ),
        // No field is every field.
        (
            r#"| convert ctime() ctime(*)"#,
            "`convert` converts `*` twice",
            "ctime(*)",
        ),
        (
            r#"| convert ctime() as x"#,
            "the new name after `as` needs as many wildcards (`*`) as its field, which `x` has not",
            "as x",
        ),
        (
            r#"| join max=1 max=2 a [search b=1]"#,
            "write the option `max` once",
            "max=2",
        ),
        (
            r#"| join overwrite=x a [search b=1]"#,
            "`overwrite` of `join` must be true or false, not `x`",
            "overwrite=x",
        ),
        (
            r#"| join max= a [search b=1]"#,
            "`max` of `join` must be a whole number from 0: write the value right after the `=`",
            "max=",
        ),
        (
            r#"| join nope=1 a [search b=1]"#,
            "`join` takes no option `nope`",
            "nope=1",
        ),
        (
            r#"| join max = 1 a [search b=1]"#,
            "write an option with no space beside its `=`: `name=value`",
            "=",
        ),
        (
            r#"| join left=L a [search b=1]"#,
            "`join` takes `left=` and `right=` together",
            "left=L",
        ),
        (
            r#"| join earlier=t a [search b=1]"#,
            "`join` takes `earlier=` with `usetime=t` only",
            "earlier=t",
        ),
        (
            r#"| join left=L right=R where L.a = 1 [search b=1]"#,
            "`where` of `join` compares a field of each side, as in `L.a=R.a`, not `L.a=1`",
            "L.a = 1",
        ),
        (
            r#"| join where L.a=R.a [search b=1]"#,
            "`where` of `join` needs `left=` and `right=`, as in `join left=L right=R where L.a=R.a`",
            "L.a=R.a",
        ),
        (
            r#"| lookup l a local=x"#,
            "`local` of `lookup` must be true or false, not `x`",
            "local=x",
        ),
        (
            r#"| inputlookup max=-1 l.csv"#,
            "`max` of `inputlookup` must be a whole number from 0, not `-1`",
            "max=-1",
        ),
        (
            r#"| inputlookup l.csv where max=1"#,
            "`inputlookup` takes `max=1` for its own option, which leaves `where` with nothing",
            "where max=1",
        ),
        (
            r#"| inputlookup where a=1"#,
            "`inputlookup` needs the name of its table or file before `where`",
            "a=1",
        ),
        (
            r#"| stats count | inputlookup l.csv"#,
            "`inputlookup` starts a search; after another command, write `inputlookup append=t`",
            "inputlookup",
        ),
        (
            r#"| inputcsv a b"#,
            "`inputcsv` takes one table or file, and `b` is one more",
            "b",
        ),
        (
            r#"| inputcsv max=1"#,
            "`inputcsv` needs the name of a file",
            "inputcsv max=1",
        ),
        (
            r#"| outputlookup create_context=APP l.csv"#,
            "`create_context` of `outputlookup` must be one of `app`, `user`, `system`, in small letters, not `APP`",
            "create_context=APP",
        ),
        (
            r#"| foreach mode=multivalue a b [eval c=1]"#,
            "this `mode` of `foreach` reads one field, and `b` is one more",
            "b",
        ),
        (
            r#"| foreach itemstr=x a [eval c=1]"#,
            "`foreach` takes `itemstr=` with `mode=multivalue`, `json_array` or `auto_collections` only",
            "itemstr=x",
        ),
        (
            r#"| spath a b"#,
            "`spath` reads one path, and `b` is one more",
            "b",
        ),
        (
            r#"| spath output=x"#,
            "`spath` with `output=` needs the path to read: add `path=...`",
            "output=x",
        ),
        (
            r#"| tojson auto(a )"#,
            "write `type(field)` with no space or comma inside the parentheses and nothing after them, not `auto(a`",
            "auto(a",
        ),
        (
            r#"| tojson a, str(a)"#,
            "`tojson` has the field `a` twice",
            "str(a)",
        ),
        (
            r#"| tojson nope=1 a"#,
            "`tojson` takes no option `nope`",
            "nope=1",
        ),
        (
            r#"| append maxtime=5"#,
            "write the subsearch of `append` last: `append [search ...]`",
            "maxtime=5",
        ),
        (
            r#"| appendcols a [search b]"#,
            "`appendcols` takes its options and then a subsearch, not `a`",
            "a",
        ),
        (
            r#"| appendpipe maxtime=5 [stats count]"#,
            "`appendpipe` takes no option `maxtime`",
            "maxtime=5",
        ),
        (
            r#"| convert a"#,
            "`convert` takes conversions such as `ctime(field)` or `num(field)`, not `a`",
            "a",
        ),
        (
            r#"| convert ctime (a)"#,
            "write the conversion with no space before the `(`: `ctime(field)`",
            "(a)",
        ),
        (
            r#"| convert ctime(a)b"#,
            "write `type(field)` with no space or comma inside the parentheses and nothing after them, not `ctime(a)b`",
            "ctime(a)b",
        ),
        (
            r#"| convert ctime(a) num(a)"#,
            "`convert` converts `a` twice",
            "num(a)",
        ),
        (
            r#"| convert ctime(a) as"#,
            "`convert` has no name after `as`",
            "as",
        ),
        (
            r#"| convert as b"#,
            "write `as` right after a conversion: `ctime(field) as name`",
            "as",
        ),
        (
            r#"| convert ctime(a*) as b"#,
            "the new name after `as` needs as many wildcards (`*`) as its field, which `b` has not",
            "as b",
        ),
    ] {
        assert_eq!(
            found(query),
            [(why.to_owned(), marked.to_owned())],
            "{query}"
        );
    }
}

/// What a macro, a `$token$`, a `<<FIELD>>` or a subsearch may give is not missed, nor counted.
#[test]
fn a_word_that_is_not_known_is_not_reported() {
    for query in [
        r#"| join left=L `rest` [search b=1]"#,
        r#"| join `options` a=b [search b=1]"#,
        r#"| join max=$max$ a [search b=1]"#,
        r#"| join left=$l$ right=R where L.a=R.a [search b=1]"#,
        r#"| lookup l a local=`flag`"#,
        r#"index=a | inputlookup `options` l.csv"#,
        r#"index=a | inputlookup append=$append$ l.csv"#,
        r#"$base$ | inputlookup l.csv"#,
        r#"`base` | inputlookup l.csv"#,
        r#"index=a [| inputlookup l.csv]"#,
        r#"| inputlookup l.csv where max=1 `terms`"#,
        r#"| inputcsv $file$"#,
        r#"| outputlookup create_context=$context$ l.csv"#,
        r#"| foreach mode=$mode$ itemstr=x a b [eval c=1]"#,
        r#"| foreach mode=multivalue a $more$ [eval c=1]"#,
        r#"| foreach mode=multivalue a <<ITEM>> [eval c=1]"#,
        r#"| spath output=x `path`"#,
        r#"| spath a $rest$"#,
        r#"| tojson auto(a)$suffix$"#,
        r#"| append `subsearch`"#,
        r#"| append maxtime=$t$ $search$"#,
        r#"| append maxtime=$t$"#,
        r#"| join type=a`t` a [search b=1]"#,
        r#"| foreach `options` a itemstr=x [eval c=1]"#,
        r#"| convert ctime(a) [search b=1] c"#,
        r#"| transaction a endswith=eval(`m`, b=1)"#,
        r#"| appendpipe `options` a [stats count]"#,
        r#"| convert ctime($field$) as $name$"#,
        r#"| convert `conversions` b"#,
        r#"| convert $function$(a) b"#,
    ] {
        assert!(found(query).is_empty(), "{query}: {:?}", found(query));
    }
}

/// Forms that look wrong, and that Splunk takes.
#[test]
fn an_argument_that_looks_wrong_is_taken() {
    for query in [
        r#"| tojson "str(a)" b"#,
        r#"| tojson "nope(a)" a"#,
        r#"| tojson foo=1"#,
        r#"| convert CTIME(_time)"#,
        r#"| addtotals sum(a*,"<<")"#,
    ] {
        assert!(!refused(query), "{query}");
    }
}

/// The last backslash of `path=C:\dir\` takes one space into the value.
#[test]
fn a_backslash_before_a_space_joins_the_next_comparison() {
    let found = |query: &str| -> Vec<String> {
        analyze(query)
            .diagnostics
            .into_iter()
            .filter(|d| d.code == "spl_parse_error")
            .map(|d| d.message)
            .collect()
    };
    assert_eq!(
        found(r"index=a path=C:\dir\ b=1"),
        [
            r#"SPL syntax error: the `\` at the end of `C:\dir\` takes the space after it into the value, and Splunk refuses the comparison that follows; write the value in quotes and its backslashes twice: `"C:\\dir\\"`"#
        ]
    );
    for refused in [
        r"index=a path=C:\dir\ b IN (1)",
        r"index=a [search path=C:\dir\ b=1]",
        r"| tstats count where path=C:\dir\ b=1",
    ] {
        assert_eq!(found(refused).len(), 1, "{refused}");
    }
    for taken in [
        r"index=a path=C:\dir\  b=1",
        r"index=a path=C:\dir\\ b=1",
        r#"index=a path="C:\\dir\\" b=1"#,
        r#"index=a path=C:\dir\ "b"=1"#,
        r"index=a path=C:\dir\ (b=1)",
        r"index=a path=C:\dir\ OR b=1",
        r"index=a path=C:\dir\ b",
        r"index=a C:\dir\ b=1",
    ] {
        assert!(found(taken).is_empty(), "{taken}: {:?}", found(taken));
    }
}

/// `limit` is the one option of `sort`. Any other name with a value is a key, as often as it is there.
#[test]
fn sort_has_one_option() {
    for query in [
        "a | sort keepevents=t keepevents=t a",
        "a | sort foo=1 a foo=2",
        "a | sort limit=3 foo=1 foo=1 a",
        "a | sort foo = 1 a",
    ] {
        assert!(!refused(query), "{query}");
    }
    for query in [
        "a | sort limit=3 limit=3 a",
        "a | sort LIMIT=3 a limit=4",
        "a | sort foo=1 limit=x a",
        "a | dedup a keepevents=t keepevents=t",
    ] {
        assert!(refused(query), "{query}");
    }
}

/// `prestats=t` hands the next command results under names of its own, so two may ask for one.
#[test]
fn tstats_takes_a_name_twice_for_the_next_command() {
    for on in ["t", "true", "TRUE", "1", "yes", "\"t\"", "`p`"] {
        let query = format!("| tstats prestats={on} count count");
        assert!(!refused(&query), "{query}");
    }
    for query in [
        "| tstats count AS a sum(b) AS a prestats=t",
        "| tstats prestats=t count by count",
        "| tstats prestats=t append=t count count",
        "| tstats prestats=t count by h, h",
        "| tstats prestats=t count where index=i by _time _time",
    ] {
        assert!(!refused(query), "{query}");
    }
    for query in [
        "| tstats count count",
        "| tstats prestats=f count count",
        "| tstats prestats=0 count count",
        "| tstats append=t count count",
        "| tstats count by count",
        "| tstats count by h, h",
        "| tstats prestats=f count by h, h",
        "| tstats prestats=t avg",
        "| sistats count count",
    ] {
        assert!(refused(query), "{query}");
    }
}
