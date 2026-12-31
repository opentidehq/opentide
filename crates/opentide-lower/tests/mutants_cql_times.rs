//! CQL: what `formatTime()` and `parseTimestamp()` take, and what they lower to.

use std::fmt::Write as _;

use opentide_lower::cql::{Definitions, lower};

fn module_with(query: &str, definitions: &Definitions) -> String {
    let lowered = lower(query, definitions).unwrap_or_else(|e| panic!("{query}: {e:?}"));
    assert_eq!(lowered.gave_up, None, "{query}");
    let written = lowered.module.write();
    let mut parts = written.split("\"at\":[");
    let mut out = parts.next().unwrap_or_default().to_owned();
    for part in parts {
        let _ = write!(
            out,
            "{}",
            part.split_once(']').map_or("", |(_, after)| after)
        );
    }
    out
}

fn module(query: &str) -> String {
    module_with(query, &Definitions::default())
}

fn format_time(rest: &str) -> String {
    module(&format!("x := formatTime({rest}, field=f)"))
}

fn boxed(module: &str, name: &str) -> bool {
    module.contains(&format!("\"box\":\"{name}\""))
}

#[test]
fn format_time_takes_english_and_no_other_locale() {
    for locale in ["US", "en", "en_GB"] {
        let module = format_time(&format!("\"%F\", locale={locale}"));
        assert!(!boxed(&module, "formatTime"), "{locale}");
    }
    for rest in ["\"%F\", locale=fr", "\"%F\", locale=?p", "\"%F\", foo=1"] {
        assert!(boxed(&format_time(rest), "formatTime"), "{rest}");
    }
}

#[test]
fn format_time_writes_each_letter_as_the_format_of_the_engine_has_it() {
    let module = format_time("\"%r %N %h\"");
    assert!(
        module.contains("\"format\":\"%I:%M:%S %p %9f %b\""),
        "{module}"
    );
    // The name of the zone is told only of UTC.
    for zone in ["", ", timezone=\"UTC\""] {
        let module = format_time(&format!("\"%Z\"{zone}"));
        assert!(module.contains("\"format\":\"UTC\""), "{module}");
    }
    assert!(boxed(
        &format_time("\"%Z\", timezone=\"Europe/Paris\""),
        "formatTime"
    ));
    assert!(!boxed(
        &format_time("\"%F\", timezone=\"Europe/Paris\""),
        "formatTime"
    ));
}

#[test]
fn format_time_writes_seconds_milliseconds_the_day_and_the_hour_as_numbers() {
    let seconds = format_time("\"%s\"");
    assert!(
        seconds.contains("\"to\":\"int\",\"unit\":\"1s\",\"fraction\":\"floor\""),
        "{seconds}"
    );
    let millis = format_time("\"%Q\"");
    assert!(
        millis.contains("\"to\":\"int\",\"unit\":\"1ms\",\"fraction\":\"floor\""),
        "{millis}"
    );
    assert!(format_time("\"%e\"").contains("\"part\":\"day\""));
    assert!(format_time("\"%k\"").contains("\"part\":\"hour\""));
}

#[test]
fn parse_timestamp_counts_in_the_unit_that_the_format_names() {
    for (word, unit) in [("seconds", "1s"), ("millis", "1ms"), ("nanos", "1ns")] {
        let module = module(&format!("parseTimestamp(\"{word}\", field=f)"));
        assert!(
            module.contains(&format!("\"to\":\"time\",\"unit\":\"{unit}\"")),
            "{module}"
        );
    }
}

/// Each thing that `parseTimestamp()` does not lower, alone.
#[test]
fn parse_timestamp_is_a_box_where_it_would_leave_something_out() {
    let base = "parseTimestamp(\"seconds\", field=f)";
    assert!(!boxed(&module(base), "parseTimestamp"));
    for query in [
        "parseTimestamp(\"seconds\", field=f, foo=1)".to_owned(),
        "parseTimestamp(\"seconds\", field=f, caseSensitive=false)".to_owned(),
        format!("{base} | @error = x"),
        format!("{base} | @timezone = x"),
        format!("{base} | h := time:hour(field=@timestamp)"),
    ] {
        assert!(boxed(&module(&query), "parseTimestamp"), "{query}");
    }
    // A saved search reads the zone too.
    let definitions = Definitions {
        saved_searches: [(
            "s".to_owned(),
            "h := time:hour(field=@timestamp)".to_owned(),
        )]
        .into(),
    };
    let saved = module_with(&format!("{base} | $s()"), &definitions);
    assert!(boxed(&saved, "parseTimestamp"), "{saved}");
}

/// A format with the month's name and a year, in the letters of Java.
#[test]
fn a_format_of_java_needs_a_month_by_name_and_a_year() {
    let query = |format: &str| format!("parseTimestamp(\"{format}\", field=f, timezone=\"Z\")");
    for (format, engine) in [
        ("MMM d yyyy", "%b %-d %Y"),
        ("MMM dd yyyy", "%b %d %Y"),
        ("yyyy/MMM/dd HH:mm:ss", "%Y/%b/%d %H:%M:%S"),
        ("MMM [ ]d yyyy", "%b %-d %Y"),
    ] {
        let module = module(&query(format));
        assert!(
            module.contains(&format!("\"format\":\"{engine}\"")),
            "{format}: {module}"
        );
    }
    for format in [
        // `[ ]` after what is no space, and two of them.
        "MMM[ ]d yyyy",
        "MMM [ ][ ]d yyyy",
        // A single `d` right before digits, a `T` that is not quoted, no month, no year.
        "MMM dyyyy",
        "MMM ddTHH yyyy",
        "d yyyy",
        "yyyy d",
        "MMM dd",
    ] {
        assert!(boxed(&module(&query(format)), "parseTimestamp"), "{format}");
    }
}
