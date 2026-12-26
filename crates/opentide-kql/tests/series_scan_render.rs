//! The edges of the grammar's rules for `make-series`, `top-nested`, `scan`
//! and `render` (#5185). The proof holds the parser to each rule, not the rule
//! to Kusto: these verdicts, as Kusto's parser gives them, hold the rules.

use opentide_kql::inspect::error_kinds;

#[track_caller]
fn verdicts(accepted: &[&str], refused: &[&str]) {
    let mut wrong = Vec::new();
    for (query, accept) in accepted
        .iter()
        .map(|q| (q, true))
        .chain(refused.iter().map(|q| (q, false)))
    {
        if error_kinds(query).is_empty() != accept {
            wrong.push((query, accept));
        }
    }
    assert!(
        wrong.is_empty(),
        "wrong verdicts (query, accepted?): {wrong:#?}"
    );
}

/// `on` is needed, then a range of `range(..)` or `step` with `from` and `to`
/// before it in that order. Lists have their `,`, `default` its `=`, and
/// `from`, `in` and `on` are no names where an aggregate starts.
#[test]
fn make_series_takes_what_its_rules_say() {
    verdicts(
        &[
            "T | make-series count() on t step 1h",
            "T | make-series kind=nonempty hint.shufflekey=a count() on t step 1h",
            "T | make-series x=count() default=0, sum(a) on t from a to b step 1h by x=a, b",
            "T | make-series count() on t from a step 1h",
            "T | make-series count() on t to b step 1h",
            "T | make-series count() on t in range(a, b, c) by x",
            "T | make-series (a, b)=f() on t step 1h",
        ],
        &[
            "T | make-series count() step 1h",
            "T | make-series on t step 1h",
            "T | make-series count() on t",
            "T | make-series count() on t from a to b",
            "T | make-series count() on t to a from b step 1h",
            "T | make-series count() on t in other(a, b, c)",
            "T | make-series count() on t in (a)",
            "T | make-series count() on t in range(a, b, c) step 1h",
            "T | make-series count() on t from a in range(a, b, c)",
            "T | make-series count() sum(a) on t step 1h",
            "T | make-series count(), on t step 1h",
            "T | make-series count() default 0 on t step 1h",
            "T | make-series count() default=0 default=1 on t step 1h",
            "T | make-series from=count() on t step 1h",
            "T | make-series in=count() on t step 1h",
            "T | make-series on=count() on t step 1h",
            "T | make-series count() on t step 1h by",
            "T | make-series count() on t step 1h by a b",
            "T | make-series count() on t step 1h by a,",
        ],
    );
}

/// Each level has its keyword, `of` and `by`; the count may be left out.
/// `with others =`, one order and `nulls first` or `last` come in that order.
#[test]
fn top_nested_takes_what_its_rules_say() {
    verdicts(
        &[
            "T | top-nested of a by count()",
            "T | top-nested 3 of x=a with others=\"o\" by y=count() desc nulls last",
            "T | top-nested 3 of a by count() nulls first",
            "T | top-nested 3 of a by count(), top-nested of b by sum(c) asc",
        ],
        &[
            "T | top-nested 3 a by count()",
            "T | top-nested 3 of by count()",
            "T | top-nested 3 of a",
            "T | top-nested 3 of a count()",
            "T | top-nested 3 of a, b by count()",
            "T | top-nested 3 of a with other=\"o\" by count()",
            "T | top-nested 3 of a with others \"o\" by count()",
            "T | top-nested 3 of a by count() nulls",
            "T | top-nested 3 of a by count() nulls last desc",
            "T | top-nested 3 of a by count() desc asc",
            "T | top-nested 3 of a by count(), 2 of b by sum(c)",
            "T | top-nested 3 of a by count(),",
        ],
    );
}

/// `order by`, `partition by` and `declare` may be left out and come in that
/// order. Each step has its keyword, a name, `:` and `;`, with no `,` between
/// two, and `output` takes `=` and `all`, `last` or `none`.
#[test]
fn scan_takes_what_its_rules_say() {
    verdicts(
        &[
            "T | scan with (step s: true;)",
            "T | scan with_match_id=m kind=x with (step s: true;)",
            "T | scan order by a, b desc partition by c, d declare (x: long=0, y: string) \
             with (step s optional output=all: true => x=1, y=\"a\"; step t output=none: false;)",
            "T | scan declare () with (step s output=last: true;)",
        ],
        &[
            "T | scan",
            "T | scan (step s: true;)",
            "T | scan with step s: true;",
            "T | scan with (step s: true;",
            "T | scan with (step s: true)",
            "T | scan with (step s true;)",
            "T | scan with (s: true;)",
            "T | scan with (step: true;)",
            "T | scan with (step s: true;, step t: true;)",
            "T | scan with (step s: true; t: true;)",
            "T | scan order a with (step s: true;)",
            "T | scan order by with (step s: true;)",
            "T | scan partition a with (step s: true;)",
            "T | scan partition by a order by b with (step s: true;)",
            "T | scan declare (x: long) order by a with (step s: true;)",
            "T | scan declare x: long with (step s: true;)",
            "T | scan declare (x: long,) with (step s: true;)",
            "T | scan with (step s output=first: true;)",
            "T | scan with (step s output last: true;)",
            "T | scan with (step s output=last optional: true;)",
            "T | scan with (step s: true =>;)",
            "T | scan with (step s: true => a;)",
            "T | scan with (step s: true => a=1 b=2;)",
            "T | scan with (step s: true => a=1,;)",
        ],
    );
}

/// The chart is needed. Before `with`, only `kind`, `accumulate` and `title`
/// come, with no `,`. In `with`, a column goes on a list only after
/// `ycolumns`, `series` or `anomalycolumns` and is none of the properties'
/// names; `title` before `with` takes no operator.
#[test]
fn render_takes_what_its_rules_say() {
    verdicts(
        &[
            "T | render timechart",
            "T | render 3Dchart kind=stacked",
            "T | render timechart kind=stacked accumulate=true title=a.b with (xaxis=log)",
            "T | render timechart with ()",
            "T | render timechart with (title=\"x\", ymin=1)",
            "T | render timechart with (ycolumns=a, b, c)",
            "T | render timechart with (series=a, b, title=\"x\")",
            "T | render timechart with (anomalycolumns=a, ['b'])",
            "T | render timechart with (title=\"x\") | take 1",
        ],
        &[
            "T | render",
            "T | render ['timechart']",
            "T | render 3h",
            "T | render 3 Dchart",
            "T | render timechart kind=stacked, accumulate=true",
            "T | render timechart xcolumn=a",
            "T | render timechart title=1+1",
            "T | render timechart with",
            "T | render timechart with title=\"x\"",
            "T | render timechart with (title)",
            "T | render timechart with (title=)",
            "T | render timechart with (title=\"x\",)",
            "T | render timechart with (title=1+1)",
            "T | render timechart with (title=a b)",
            "T | render timechart with (ycolumns=\"a\")",
            "T | render timechart with (title=\"x\", b)",
            "T | render timechart with (ycolumns=a, title=\"x\", b)",
            "T | render timechart with (ycolumns=a b)",
            "T | render timechart with (ycolumns=a,)",
            "T | render timechart with (title=\"x\") kind=stacked",
            "T | render timechart with (title=\"x\") with (title=\"y\")",
        ],
    );
}

/// After a list of columns, each of `render`'s property names is a property
/// that misses its value, never one more column.
#[test]
fn a_property_of_render_is_no_column() {
    let words = [
        "accumulate",
        "anomalycolumns",
        "legend",
        "series",
        "title",
        "xaxis",
        "xcolumn",
        "xmax",
        "xmin",
        "xtitle",
        "yaxis",
        "ycolumns",
        "ymax",
        "ymin",
        "ysplit",
        "ytitle",
    ];
    for word in words {
        let query = format!("T | render timechart with (ycolumns=a, {word})");
        assert!(!error_kinds(&query).is_empty(), "{query}");
    }
}
