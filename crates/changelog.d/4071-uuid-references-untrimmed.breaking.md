#### `opentide-analysis`
- **`SignalLibrary::signal` and `SignalLibrary::refs` do not trim the UUID.** A UUID compares by its exact text with ASCII letters folded, so a value with blanks around a UUID names no signal, as `opentide validate` has it ([#4071](https://github.com/opentidehq/opentide/issues/4071)).
#### `opentide-workspace`
- **`Index::signal` and the coverage views do not trim the UUID they look up.** A `reuse` or a `detection_model` with blanks around a UUID resolves to no signal: `effective_signals`, `bound_signals`, `bound_owners`, the coverage reports, the object view's links and the catalogue's edges leave it out, where `Index::signal` trimmed its needle and `Index::object` never did ([#4071](https://github.com/opentidehq/opentide/issues/4071)).
