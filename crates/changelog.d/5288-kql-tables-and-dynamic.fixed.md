#### `opentide-kql`
- **`arg("").Resources` and `adx("…").T` are tables**, as those of `workspace("…")` are ([#5288](https://github.com/opentidehq/opentide/issues/5288)).
- **`dynamic(...)` takes typed values**: `dynamic({"at": datetime(2024-01-01)})`, `dynamic([1d])`, another `dynamic(...)` ([#5288](https://github.com/opentidehq/opentide/issues/5288)).
- **A function takes a piped table in parentheses**: `f((T | where a == 1))` ([#5288](https://github.com/opentidehq/opentide/issues/5288)).
