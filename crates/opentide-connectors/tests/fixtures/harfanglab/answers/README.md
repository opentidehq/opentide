# HarfangLab write answers

What a HarfangLab tenant answers a rule's create (`POST`) or update (`PUT`), as
`crates/opentide-connectors/tests/harfanglab.rs` serves them to the deployer (#4193). They stand in
for recordings of a HarfangLab 6.3 tenant: replace each with the tenant's own answer once one is
recorded.

| File | Answer | What is known |
|------|--------|---------------|
| `refused.json` | HTTP 200, the tenant's compiler refused the rule | #4193 records HTTP 200 with `status[0].status: false` and the compiler's error. The member that holds the error (`error` here) is not recorded: the deployer keeps the whole entry as its text, so no member name is relied on. |
| `stored.json` | the tenant stored the rule | Assumed: `status[0].status: true`. |
| `echoed.json` | the rule echoed back, no `status` list | Assumed: a stored write answers the rule with its `id`, as the cassette stand-in (`tests/cassettes/harfanglab/tenant.py`) does. |
