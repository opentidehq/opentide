//! The mutation row on `Call::unnamed` (#5482).

use opentide_core::ByteSpan;
use opentide_cql::reading::{Arg, Call, Expr, Kind};

fn value() -> Arg {
    Arg::of(Expr {
        at: ByteSpan::new(0, 1),
        is: Kind::Text("x".to_owned()),
    })
}

#[test]
fn an_unnamed_argument_is_stray_where_no_parameter_takes_one() {
    let at = ByteSpan::new(0, 1);
    let mut drop = Call::bare("dropEvent", at);
    drop.unnamed(value());
    assert!(drop.stray);
    // `count`'s unnamed parameter is `field`.
    let mut count = Call::bare("count", at);
    count.unnamed(value());
    assert!(!count.stray);
    assert_eq!(count.args[0].0, "field");
}
