#### `opentide-kql`
- **An operator's name with a hyphen is one word**, as Kusto reads it: `where top-nested == 1` is an error that says to write `['top-nested']`, where it was read as `top - nested`; `top-nestedb` is a subtraction and was an error ([#5314](https://github.com/opentidehq/opentide/issues/5314)).
