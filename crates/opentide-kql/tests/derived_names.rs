//! The name Kusto gives a column left unnamed (#3445): `summarize … by
//! tostring(A)` makes `A`, `strlen(A)` makes `strlen_A`, `d.a` makes `d_a`,
//! anything else `Column1`, `Column2` …; `extend` and `project` name theirs
//! the same way. Each row is what the KQL oracle (scripts/engine/oracles)
//! gives. Where two columns would share a name, Kusto renames or rejects
//! one, and the pass leaves the columns unknown.

#![expect(
    clippy::expect_used,
    reason = "a test helper outside #[test] functions: a panic fails the test"
)]

use opentide_kql::schema::Known;
use opentide_kql::{Dialect, columns};

/// A table of every kind the rows read.
const D: &str = "let D = datatable(Actor:string, Action:string, T:datetime, N:long, d:dynamic)\
                 [\"a\", \"b\", datetime(2020-01-01), 1, dynamic({\"a\":1})];";

/// The columns the query's last pipeline leaves, with their types, or `None`
/// when the pass does not know them.
fn output(query: &str) -> Option<Vec<String>> {
    let analysis = columns(&format!("{D} {query}"), Dialect::Sentinel);
    let pipeline = analysis
        .pipelines
        .iter()
        .max_by_key(|p| p.span.end)
        .expect("a pipeline");
    let schema = pipeline
        .stages
        .last()
        .map_or(&pipeline.source, |s| &s.output);
    (schema.known != Known::Open).then(|| {
        schema
            .columns
            .iter()
            .map(|c| format!("{}:{}", c.name, c.type_name.as_deref().unwrap_or("?")))
            .collect()
    })
}

/// Each query over `D` and the columns it leaves, named as the KQL oracle names
/// them; a type the pass does not work out (`gettype`'s, say) is `?`.
const DERIVED: &[(&str, &[&str])] = &[
    // `summarize`'s keys.
    (
        "D | summarize count() by tostring(Actor)",
        &["Actor:string", "count_:long"],
    ),
    (
        "D | summarize count() by tostring(tostring(Actor))",
        &["Actor:string", "count_:long"],
    ),
    (
        "D | summarize count() by (Actor)",
        &["Actor:string", "count_:long"],
    ),
    (
        "D | summarize count() by strlen(Actor)",
        &["strlen_Actor:long", "count_:long"],
    ),
    (
        "D | summarize count() by strlen(tostring(Actor))",
        &["strlen_Actor:long", "count_:long"],
    ),
    (
        "D | summarize count() by tostring(strlen(Actor))",
        &["strlen_Actor:string", "count_:long"],
    ),
    (
        "D | summarize count() by tostring(d.a)",
        &["d_a:string", "count_:long"],
    ),
    (
        "D | summarize count() by tostring(d['a']), tostring(d[0])",
        &["d_a:string", "d_0:string", "count_:long"],
    ),
    (
        "D | summarize count() by gettype(Actor)",
        &["type_Actor:?", "count_:long"],
    ),
    (
        "D | summarize count() by make_datetime(T)",
        &["T:?", "count_:long"],
    ),
    (
        "D | summarize count() by column_ifexists(\"Actor\", \"\")",
        &["Actor:?", "count_:long"],
    ),
    (
        "D | summarize count() by ingestion_time()",
        &["$IngestionTime:?", "count_:long"],
    ),
    (
        "D | summarize count() by tostring(N + 1)",
        &["Column1:string", "count_:long"],
    ),
    (
        "D | summarize count() by tostring(toupper(Actor))",
        &["Column1:string", "count_:long"],
    ),
    ("D | summarize count() by -N", &["Column1:?", "count_:long"]),
    (
        "D | summarize count() by toupper(Actor), tolower(Action)",
        &["Column1:string", "Column2:string", "count_:long"],
    ),
    (
        "D | summarize count() by startofweek(T)",
        &["Column1:?", "count_:long"],
    ),
    (
        "D | summarize count() by make_timespan(1, 2)",
        &["Column1:?", "count_:long"],
    ),
    // Only a one-argument call is named after its argument.
    (
        "D | summarize count() by make_timespan(N, 2)",
        &["Column1:?", "count_:long"],
    ),
    // A name two keys share is suffixed.
    (
        "D | summarize count() by bin(T, 1h), floor(N, 2), round(N)",
        &["T:datetime", "N:long", "N1:?", "count_:long"],
    ),
    (
        "D | summarize count() by Actor, bin(T, 1h), T",
        &["Actor:string", "T:datetime", "T1:datetime", "count_:long"],
    ),
    // `extend`: a derived name replaces the column it names.
    (
        "D | extend tostring(N)",
        &[
            "Actor:string",
            "Action:string",
            "T:datetime",
            "N:string",
            "d:dynamic",
        ],
    ),
    (
        "D | extend strlen(Actor), d[0]",
        &[
            "Actor:string",
            "Action:string",
            "T:datetime",
            "N:long",
            "d:dynamic",
            "strlen_Actor:long",
            "d_0:?",
        ],
    ),
    (
        "D | extend toupper(Actor), 1",
        &[
            "Actor:string",
            "Action:string",
            "T:datetime",
            "N:long",
            "d:dynamic",
            "Column1:string",
            "Column2:long",
        ],
    ),
    (
        "D | extend toupper(Actor) | project Column1",
        &["Column1:string"],
    ),
    // `project`.
    (
        "D | project tostring(Actor), strlen(Actor), toupper(Actor), d.a, gettype(N)",
        &[
            "Actor:string",
            "strlen_Actor:long",
            "Column1:string",
            "d_a:?",
            "type_N:?",
        ],
    ),
    ("D | project Actor, (N)", &["Actor:string", "N:long"]),
    // An item named after a derived one: in `extend` it wins.
    (
        "D | extend strlen(Actor), strlen_Actor = 1",
        &[
            "Actor:string",
            "Action:string",
            "T:datetime",
            "N:long",
            "d:dynamic",
            "strlen_Actor:long",
        ],
    ),
    // `serialize`, where no name is the input's.
    (
        "D | serialize strlen(Actor)",
        &[
            "Actor:string",
            "Action:string",
            "T:datetime",
            "N:long",
            "d:dynamic",
            "strlen_Actor:long",
        ],
    ),
    // The scalar forms of `hll_merge` and `tdigest_merge` name a column of
    // their own.
    (
        "D | extend hll_merge(d, d)",
        &[
            "Actor:string",
            "Action:string",
            "T:datetime",
            "N:long",
            "d:dynamic",
            "hll_merged_result:?",
        ],
    ),
    (
        "D | project merge_tdigest(d, d)",
        &["tdigests_merge_result:?"],
    ),
    (
        "D | project tdigest_merge(d, d)",
        &["tdigests_merge_result:?"],
    ),
    // `arg_max(T, *)` copies the input's columns but those a key is: the
    // column itself, in parentheses, or converted to its own type. One a key
    // converts to another type, or reads through more, it copies, renamed.
    (
        "D | summarize arg_max(T, *) by tostring(Actor)",
        &[
            "Actor:string",
            "T:datetime",
            "Action:string",
            "N:long",
            "d:dynamic",
        ],
    ),
    (
        "D | summarize arg_max(T, *) by (tostring(Actor))",
        &[
            "Actor:string",
            "T:datetime",
            "Action:string",
            "N:long",
            "d:dynamic",
        ],
    ),
    (
        "D | summarize arg_max(T, *) by tolong(N)",
        &[
            "N:long",
            "T:datetime",
            "Actor:string",
            "Action:string",
            "d:dynamic",
        ],
    ),
    (
        "D | summarize arg_max(T, *) by tostring(tostring(Actor))",
        &[
            "Actor:string",
            "T:datetime",
            "Actor1:string",
            "Action:string",
            "N:long",
            "d:dynamic",
        ],
    ),
    (
        "D | summarize arg_max(T, *) by tostring((Actor))",
        &[
            "Actor:string",
            "T:datetime",
            "Actor1:string",
            "Action:string",
            "N:long",
            "d:dynamic",
        ],
    ),
    (
        "D | summarize arg_max(T, *) by toint(N)",
        &[
            "N:int",
            "T:datetime",
            "Actor:string",
            "Action:string",
            "N1:long",
            "d:dynamic",
        ],
    ),
    (
        "D | summarize arg_max(T, *) by tostring(N)",
        &[
            "N:string",
            "T:datetime",
            "Actor:string",
            "Action:string",
            "N1:long",
            "d:dynamic",
        ],
    ),
    (
        "D | summarize arg_max(T, *) by todouble(N)",
        &[
            "N:real",
            "T:datetime",
            "Actor:string",
            "Action:string",
            "N1:long",
            "d:dynamic",
        ],
    ),
    (
        "D | summarize arg_max(T, *) by tostring(d)",
        &[
            "d:string",
            "T:datetime",
            "Actor:string",
            "Action:string",
            "N:long",
            "d1:dynamic",
        ],
    ),
    // The type of each conversion, as Kusto types it.
    (
        "D | project a = todecimal(N), b = toguid(Actor), c = totime(N), e = toobject(Actor)",
        &["a:decimal", "b:guid", "c:timespan", "e:dynamic"],
    ),
    // Kusto's averages and spreads are reals.
    (
        "D | summarize avg(N), avgif(N, true), stdev(N), variance(N)",
        &[
            "avg_N:real",
            "avgif_N:real",
            "stdev_N:real",
            "variance_N:real",
        ],
    ),
    (
        "D | summarize a = avg(N), b = avgif(N, true), c = stdev(N), e = variance(N)",
        &["a:real", "b:real", "c:real", "e:real"],
    ),
    // A key that converts a column to its own type is that column: Kusto copies
    // no second one into `arg_max(T, *)`, for any of the conversions.
    (
        "D | project T, I = toint(N) | summarize arg_max(T, *) by toint(I)",
        &["I:int", "T:datetime"],
    ),
    (
        "D | project T, R = todouble(N) | summarize arg_max(T, *) by toreal(R)",
        &["R:real", "T:datetime"],
    ),
    (
        "D | project T, R = todouble(N) | summarize arg_max(T, *) by todouble(R)",
        &["R:real", "T:datetime"],
    ),
    (
        "D | project T, M = todecimal(N) | summarize arg_max(T, *) by todecimal(M)",
        &["M:decimal", "T:datetime"],
    ),
    (
        "D | project T, B = tobool(N) | summarize arg_max(T, *) by tobool(B)",
        &["B:bool", "T:datetime"],
    ),
    // Kusto reports `toguid` of a guid (KS141), and names the columns so.
    (
        "D | project T, G = toguid(Actor) | summarize arg_max(T, *) by toguid(G)",
        &["G:guid", "T:datetime"],
    ),
    (
        "D | project T, S = totimespan(N) | summarize arg_max(T, *) by totimespan(S)",
        &["S:timespan", "T:datetime"],
    ),
    (
        "D | project T, S = totimespan(N) | summarize arg_max(T, *) by totime(S)",
        &["S:timespan", "T:datetime"],
    ),
    (
        "D | project T, S = totimespan(N) | summarize arg_max(T, *) by toint(S)",
        &["S:int", "T:datetime", "S1:timespan"],
    ),
    (
        "D | summarize arg_max(N, *) by todatetime(T)",
        &[
            "T:datetime",
            "N:long",
            "Actor:string",
            "Action:string",
            "d:dynamic",
        ],
    ),
    // Kusto rejects a dynamic key (KS116), and names the columns so.
    (
        "D | summarize arg_max(T, *) by todynamic(d)",
        &[
            "d:dynamic",
            "T:datetime",
            "Actor:string",
            "Action:string",
            "N:long",
        ],
    ),
];

/// Where two columns would share a name (Kusto renames the second, as `N1`,
/// or rejects it), or the pass cannot say what Kusto names a column.
const UNKNOWN: &[&str] = &[
    "D | project tostring(N), N",
    "D | project Actor, tostring(Actor)",
    "D | extend strlen_Actor = 1, strlen(Actor)",
    "D | extend Column1 = 1 | extend toupper(Actor)",
    "D | summarize count() by MyFunction(Actor)",
    "D | project toscalar(D | count)",
    // The KQL oracle numbers `ColumnN` on from the query's earlier operators
    // (`Column2` for each of these); the operator alone may not.
    "D | extend toupper(Actor) | project tolower(Action)",
    "D | summarize count() by toupper(Actor) | project tolower(Column1)",
    "D | project toupper(Actor), Action | summarize count() by tolower(Action)",
    "let A = D | project toupper(Actor); D | project tolower(Actor)",
    "D | extend toupper(Actor) | project-rename X = Column1 | extend tolower(Action)",
    // `serialize` renames a name the input has (`N1`, `Actor1`).
    "D | serialize tostring(N)",
    "D | serialize Actor = 1",
    // In `project`, an item named after an earlier one is renamed
    // (`strlen_Actor1`, `d_a1`, `Column11`).
    "D | project strlen(Actor), strlen_Actor = 1",
    "D | project d.a, d_a = 1",
    "D | project toupper(Actor), Column1 = 1, tolower(Actor)",
    // The aggregates `hll_merge` and `tdigest_merge` (Kusto's `hll_merge_d`,
    // `merge_tdigests_d`): the pass does not name them, nor takes the name of
    // their scalar forms.
    "D | summarize hll_merge(d), tdigest_merge(d)",
    // A key named after a derived key: Kusto gives one column for both here.
    "D | summarize count() by strlen(Actor), strlen_Actor = Action",
];

#[test]
fn an_unnamed_column_is_named_as_kusto_names_it() {
    let mut wrong = Vec::new();
    for (query, expected) in DERIVED {
        let expected: Vec<String> = expected.iter().map(ToString::to_string).collect();
        let found = output(query);
        if found.as_ref() != Some(&expected) {
            wrong.push(format!(
                "{query}\n  expected {expected:?}\n  found {found:?}"
            ));
        }
    }
    for query in UNKNOWN {
        if let Some(found) = output(query) {
            wrong.push(format!("{query}\n  expected unknown\n  found {found:?}"));
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

/// The names are columns a later operator reads: a misspelt one is reported
/// where the pass left the output unknown before (#3445).
#[test]
fn a_derived_name_is_read_after_it_and_a_misspelt_one_reported() {
    let errors = |query: &str| -> Vec<String> {
        opentide_kql::analyze(&format!("{D} {query}"), Dialect::Sentinel)
            .diagnostics
            .into_iter()
            .map(|d| d.message)
            .collect()
    };
    assert!(errors("D | summarize count() by tostring(Actor) | where Actor == 'a'").is_empty());
    assert_eq!(
        errors("D | summarize count() by tostring(Actor) | where Actr == 'a'"),
        ["'Actr' is not a column after `summarize`"]
    );
    assert_eq!(
        errors("D | project strlen(Actor) | where Actor > 1"),
        ["'Actor' is not a column after `project`"]
    );
}
