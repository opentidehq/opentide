---
title: HarfangLab
description: HarfangLab rules in opentide. Set up a tenant, write a rule, and what is checked.
---

# HarfangLab

## HarfangLab live validation

`opentide validate query --platform harfanglab --live` sends each Sigma rule to each tenant deploy would send it to, as a dry run of its create (`POST /api/data/threat_intelligence/SigmaRule/` with `dry_run: true`): the tenant compiles the rule and stores nothing. The rule is sent disabled, under an id made for the check and never its own, so the copy deployed there is never touched. A rule the tenant refuses fails with HarfangLab's message. An answer that says nothing about the rule leaves it unchecked, and the run exits `2`.

HarfangLab 6.3.25 is the version known to honour the dry run. The check does not trust the version: until a tenant has accepted a rule and stored nothing, opentide reads the check's id before and after each request. If the tenant stored the rule, the run stops, fails, and names the tenant and the id of the disabled rule for you to delete.

**YARA rules are not checked on the tenant.** HarfangLab ignores the dry run on a YARA file and would store it, so opentide never sends one. A run with both kinds checks the Sigma rules, warns how many YARA rules it left out, and gives that number as `rules_not_checked` in `--json`. A run of YARA rules alone is `skipped` with `supported: false`, and exits `0`. YARA is checked offline, without `--live`.

The API token needs the permission to create Sigma rules, as a deploy does ([doctor](../../cli/doctor.md#tenant-setup)).
