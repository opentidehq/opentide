# datadog_ocsf_value

A literal compared with an OCSF enum attribute (`@ocsf.class_uid`, `@ocsf.severity_id`, any `*_id`) is not one of the values OCSF defines for it, so it never matches an event.

Severity: warning. Reported by the analysis engine on a Datadog log search: on a `datadog` block's queries (profile `rule`) in `opentide validate` and the editor, and on a `.datadog` file or a `system: datadog` hunt (profile `search`).

An OCSF `*_id` attribute holds one number of a fixed list (`severity_id`: 0 to 6 and 99; `class_uid`: the uid of an event class, `3002` for Authentication; `type_uid`: `class_uid * 100 + activity_id`). A rule does not name the class it reads, so at the event root a value is reported only when no class has it. The name attributes whose list is closed (`@ocsf.class_name`, `@ocsf.category_name`) take the captions OCSF gives, compared without regard to case; the others (`@ocsf.severity`, `@ocsf.status`) carry a producer's own label when the id is 99 (Other), so they are not checked. A Windows, Linux or macOS extension's class is numbered from 100000 (`@ocsf.class_uid:201001` is Windows' Registry Key Activity) and is checked like a core one, so `@ocsf.class_uid:201099` is reported. The uids of a vendor's own extension (a `class_uid` from 400000, a `type_uid` from 40000000, a `category_uid` from 30) are not checked: OCSF's catalog does not hold them. A wildcard (`@ocsf.class_uid:30*`), a comparison (`>=4`) and a range (`[4 TO 6]`) are not checked.

## Example

```datadog
@ocsf.severity_id:7
```

## How to fix

Use a value OCSF lists: `@ocsf.severity_id:(4 OR 5)`. A caption written where the number goes (`@ocsf.severity_id:High`) belongs in the name attribute (`@ocsf.severity:High`) or is its number (`4`).
