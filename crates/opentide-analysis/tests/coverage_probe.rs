//! Temporary (#5271): the only caller of a generic function of another crate.

#[test]
fn the_generic_probe_is_run_from_here() {
    assert_eq!(opentide_kql::coverage_probe_generic(1_u32), 2);
}
