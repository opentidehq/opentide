# harfanglab_rule_lookup_failed

What the tenant holds of the rule's YARA file is not known, so nothing was written.

Severity: error. Reported by `opentide deploy` on a `harfanglab` block with a `yara` rule (harfanglab-1.0). One of:

- The list of YARA files is not complete: a page failed or did not read, a file has no `id`, `content` or `source_id` member, fewer files were read than the list's `count`, or it passed 1000 pages. Deploy never creates a file it could not look up.
- The recorded file answered `404`, but the tenant still lists it, in another source for instance. A `404` alone does not prove a file is gone: the recorded id is kept.
- The tenant has no YARA source (`yara_source_id`, else `source_id`): nothing is looked up or proven gone, and no YARA file is deleted there.

A refused token stops the tenant instead.

## Example

```text
harfanglab_rule_lookup_failed: YARA file 42 answered 404, but the tenant lists it in source 7: check `yara_source_id`. Nothing was written and the recorded id is kept.
```

## How to fix

Set the tenant's `yara_source_id` to the source that holds its YARA files, or run the deploy again if the list failed. Check that the API token may read `/api/data/threat_intelligence/YaraFile/`.
