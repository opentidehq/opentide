#### `opentide-kql`
- **`materialize(...)` is refused where Kusto refuses it.** It must be the whole value of a `let`: `materialize(T) | take 1`, `join (materialize(T))`, `toscalar(materialize(T))` and `let x = materialize(T) | take 1;` were accepted and failed to deploy ([#5370](https://github.com/opentidehq/opentide/issues/5370)).
