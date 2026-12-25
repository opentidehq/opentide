#### `opentide-kql`
- **KQL: a bracketed name reads after a keyword used as a column, however often** ([#5430](https://github.com/opentidehq/opentide/issues/5430)). A query with five or more names such as `step ['a']` or `on ['a']` was refused, and so was `['database']('d').T` after `join kind=inner`. A name with a line break in it is now refused with blanks inside its brackets too, as in Kusto.
