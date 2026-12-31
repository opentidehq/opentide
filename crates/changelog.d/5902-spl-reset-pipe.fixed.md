#### `opentide-spl`
- **A pipe may touch a `reset_before` or `reset_after` condition** ([#5902](https://github.com/opentidehq/opentide/issues/5902)): in `streamstats count reset_after=(a=1)|search src_ip=10.0.0.0/8`, and after a condition in quotes, the searches after the pipe were read as an expression, and valid ones were syntax errors.
