# Graylog drift fixtures

**Every fixture here is synthetic.** None is a recorded answer of a Graylog
tenant. They were written by hand to the shape `opentide deploy --dry-run`
shows for a Graylog 7.2 rule (`compiled.json`: a create body, `entity` and
`share_request`) and to the shape `GET /api/events/definitions/{id}` answers
(`held/`: the bare definition with the members Graylog writes itself).

Where each shape comes from:

- The member names of a definition, and `state`, `scheduler`, `storage`,
  `updated_at` and `matched_at` beside it: Graylog's `EventDefinitionDto` and
  `EventDefinitionsResource` (`GET {definitionId}` returns the bare DTO, and
  a missing definition throws `NotFoundException("Event definition <id>
  doesn't exist")`), and this connector's `SERVER_FIELDS`.
- The values Graylog writes itself (`id`, `updated_at`, `_entity_source`,
  the `scheduler` object) are plausible, not recorded. `remediation_steps`,
  `event_procedure` and a `count` series' `"field": null` are cases of
  "a member the tenant answers empty"; whether a given Graylog version
  answers them is not verified.
- `with-placeholder.json` writes aliases as `<tenant:…>` placeholders. The
  compiler does not write them today (an offline compile leaves aliases out;
  a tenant compile resolves them to ids), so these cases hold the generic
  placeholder rule of drift 1.3, not a Graylog answer.

Cases: `cases.json` names a compiled variant (`compiled/<name>.json`) or
`"disabled": true` where a case needs one. `expected/<case>.json` is the
verdict and the differences the read-back must report.

`false_member_added_on_the_tenant` holds a `muted: false` member that no
Graylog version is known to answer; it stands for any member the tenant holds
as `false` and a deploy does not send. `unchanged` takes a `false` to be a
value (the profile's `false_is_empty` is `false`), so it is a difference.
