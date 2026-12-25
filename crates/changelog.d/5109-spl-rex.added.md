#### `opentide-spl`
- **`analyze` checks `rex` and a backslash before a space** ([#5109](https://github.com/opentidehq/opentide/issues/5109)): `spl_command_arguments` also reports a `rex` pattern with no named group and a broken `mode=sed` expression, and `spl_parse_error` reports `path=C:\dir\ b=1`.
