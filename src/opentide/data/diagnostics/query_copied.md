# query_copied

Two or more enabled blocks on one platform, with a tenant in common, run the same query. Either every alert comes twice, or a rule was copied and its query was never changed: then what the copy is named after is not detected.

Severity: warning. Reported by `opentide lint` (its `queries` check) once for the whole group, at the query of the first rule. The other rules are named with it, and listed as `places` in `--json`. With `--file` or `--changed` a rule is compared with every other one, and the finding is reported if one of the group is in the selected files. The editor does not show it: it needs the other files.

The queries are compared without their comments and spacing, together with every setting of the block that decides what is found or whether it alerts, such as a threshold, an index or an exclusion. A HarfangLab YARA rule written as `strings` and `condition` is compared with its comments. The schedule, suppression, severity, title and response actions do not count, so a scheduled rule beside its near-real-time twin is reported. A rule whose status disables or removes it is not compared. On a platform without a configured tenant, blocks are compared unless their `tenants` lists have nothing in common.

## Example

```yaml
# objects/rules/large-groups-with-generic-all.yaml
name: Large groups with GenericAll
configurations:
  sentinel:
    enabled: true
    query: |
      Paths
      | where Finding == "LargeGroupsPSRemote"
```

```yaml
# objects/rules/large-groups-with-ps-remote.yaml
name: Large groups with PS Remote
configurations:
  sentinel:
    enabled: true
    query: |
      Paths
      | where Finding == "LargeGroupsPSRemote"
```

## How to fix

Give the copy its own query, or keep one of the two rules:

```yaml
    query: |
      Paths
      | where Finding == "LargeGroupsGenericAll"
```

If the rules differ in schedule on purpose, say so at the query of one of them:

```yaml
configurations:
  sentinel:
    # opentide:allow query_copied -- the scheduled rule covers late events
    query: |
```
