//! Growth, never absolute time: four times the input costs about four times the work.

mod support;

use opentide_leql::{Context, Profile, analyze_with};
use std::time::{Duration, Instant};

fn time(source: &str) -> Duration {
    let catalog = support::catalog();
    let context = Context {
        profile: Profile::Rule,
        catalog: Some(&catalog),
        event_types: &[],
    };
    (0..3)
        .map(|_| {
            let start = Instant::now();
            let _ = analyze_with(source, &context);
            start.elapsed()
        })
        .min()
        .unwrap_or_default()
}

#[test]
fn long_and_broken_input_grows_linearly() {
    let shapes: [fn(usize) -> String; 7] = [
        |n| format!("where(a{})", " a".repeat(n)),
        |n| "(".repeat(n),
        |n| ")".repeat(n),
        |n| "where(".repeat(n),
        |n| "\"'/".repeat(n),
        |n| {
            format!(
                "from(event_type = door_entry) where(x=1{})",
                " AND x=1".repeat(n)
            )
        },
        |n| {
            format!(
                "from(event_type = door_entry) where({}a)",
                "nope=1 ".repeat(n)
            )
        },
    ];
    for shape in shapes {
        let (small, large) = (time(&shape(4_000)), time(&shape(16_000)));
        // Linear is 4 times; quadratic is 16.
        assert!(
            large < small * 10 + Duration::from_millis(20),
            "{}: {small:?} then {large:?}",
            shape(2)
        );
    }
}
