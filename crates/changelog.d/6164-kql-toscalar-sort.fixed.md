#### `opentide-lower`
- **KQL: `toscalar` takes the first row of a sorted table.** `toscalar(T | sort by n desc)` gave the value of any row, because the sort was left out. The order is now also kept where the rows go through `as`, `invoke`, `mv-apply` or the parameter of a function, so that `take` after them takes the right rows ([#6164](https://github.com/opentidehq/opentide/issues/6164)).
- **KQL: `toscalar(U)` reads the `let` named `U`**, also where a column of the rows has that name ([#6165](https://github.com/opentidehq/opentide/issues/6165)).
