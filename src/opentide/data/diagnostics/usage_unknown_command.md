# usage_unknown_command

The command line names a command that does not exist.

Exit 2, as `failure.code`. `failure.suggestion` names the closest command.

## Example

```bash exit=2
opentide valdiate
```

## How to fix

Run the command named by the tip (`a similar subcommand exists`) or by `failure.suggestion`, or `opentide --help` for the list. In an agent, `opentide commands --json` prints the whole command tree.
