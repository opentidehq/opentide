# deploy_bulk_refused

`deploy` would change more rules on a tenant than `max_changed_rules` allows, and was not asked to.

Exit 2, as `failure.code`. Nothing was sent. `bulk` lists each tenant over the limit with the number of rules it would change.

## Example

```text
opentide deploy --strategy RELEASE
```

## How to fix

A change this wide is usually a migration, a bulk rename or a reformat: check the diff first. Then pass `--allow-bulk`, or set `OPENTIDE_ALLOW_BULK=1` in CI, or raise `max_changed_rules` under `[deployment]` in `.opentide/configurations/deployment.toml` (`0` turns the guard off). `deploy --all` is exempt, except for the retirements of `--prune`.
