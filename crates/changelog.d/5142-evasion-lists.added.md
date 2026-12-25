#### `opentide-analysis`

- **Lists of names that stand in for each other** ([#5142](https://github.com/opentidehq/opentide/issues/5142)). The new `robustness` module reads 333 sets of programs, audit events and places that are one thing under several names or do the same job, such as `powershell.exe` and `pwsh.exe`. It also lists the ways to write an option, and who writes each log field. Every set cites its source. The coming evasion lints use them; `opentide validate` reports nothing new yet.
