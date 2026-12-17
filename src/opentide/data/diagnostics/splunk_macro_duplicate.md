# splunk_macro_duplicate

Two enabled `[[macros]]` entries define one macro on a tenant.

Severity: error. Reported by `opentide validate` (its `configuration` check) at the second entry's `name`. A macro is its name, its argument count and its app (the entry's `app`, else the tenant's): one enabled entry per tenant for each. And a name and argument count can be shared globally by one entry only.

## Example

```text
splunk_macro_duplicate: the macro `corp_hosts(1)` is defined twice in app 'search' on tenant 'prod'
```

## How to fix

Remove or disable (`enabled = false`) one of the entries, or narrow their `tenants` so that they do not meet.
