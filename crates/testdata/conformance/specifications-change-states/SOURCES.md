# specifications-change-states

The fixtures of the `--change-states` file (`schemas/change-states.1.0.schema.json`,
`specs/deployment-state.md` "On merge (fold)"), copied from opentidehq/specifications
`fixtures/change-states/` at d031f2d (deployment-state 1.25). Each file of `valid/` is read;
each file of `invalid/` is refused (`crates/opentide-workspace/src/state/fold_tests.rs`,
`the_specifications_change_states_fixtures_read_as_specified`). Duplicate keys are refused
outside the schema, as the specification says.
