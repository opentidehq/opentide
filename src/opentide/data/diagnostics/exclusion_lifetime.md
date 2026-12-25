# exclusion_lifetime

An exclusion's `expires` is too far ahead to be reviewed.

Severity: error; a warning with no base to compare with. Reported by `opentide validate` (check `schema`) and the language server.

The limit is `max_lifetime` of `exclusions.toml` (365 days by default). Only an entry you add or change against the merge base with the default branch is checked, and it is compared with the date of the head commit, so a commit validates the same on any day. Any change to what the entry says counts, a wider `match` or a new name included; its layout does not. On a push to the default branch, where the merge base is the pushed commit itself, the entry is compared with the commit the branch held before the push (GitHub's `before`, GitLab's `CI_COMMIT_BEFORE_SHA`, or `OPENTIDE_PUSH_BASE`), which the checkout must hold. An unchanged entry is not checked again.

With no base to compare with (no git checkout, no default branch, or a shallow clone without the merge base), every entry is compared with today's date, and the finding is a warning. In CI, check out the full history to get the error.

## Example

```yaml
exclusions:
  - name: scanner
    reason: The vulnerability scanner signs in from these hosts
    owner: soc-platform
    expires: 2999-01-01
    match: [{field: Account, is: scanner}]
```

## How to fix

Set a date within `max_lifetime`, and renew it when it comes if the exclusion is still needed.
