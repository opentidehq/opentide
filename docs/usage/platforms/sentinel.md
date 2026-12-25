---
title: Microsoft Sentinel
description: Microsoft Sentinel rules in opentide. Set up a tenant, write a rule, and what is checked.
---

# Microsoft Sentinel

## Sentinel techniques

**The block's `alert.techniques` is sent; otherwise the objective's.** `alert.tactics` is sent when the block sets it, even when the techniques come from the objective; otherwise the tactics are those of the techniques that are sent. An empty `alert.techniques` or `alert.tactics` counts as unset. Whatever is sent is held to ATT&CK v18 below.

In a Sentinel body, `techniques` holds parent technique ids and `subTechniques` the sub-technique ids: an objective mapped to `T1556.009` is sent as `"techniques": ["T1556"]` and `"subTechniques": ["T1556.009"]`, because ARM rejects a sub-technique in `techniques`. A sub-technique listed in `alert.techniques` is split the same way. Sentinel is aligned to ATT&CK v18, and ARM rejects an id it does not know, so each id Sentinel does not take is changed (an objective's, since `alert.techniques` takes v18 ids only), and each change earns a `technique_newer_than_sentinel_attack` warning that names the rule, the id and what is sent instead (in the log, and in the dry run's `warnings` on the rule's entry in `payloads`):

- an id newer than v18 is sent as the v18 id or ids it replaced (`T1685.002` as `T1562.008`); with none, a sub-technique sends its v18 parent (`T1027.018` as `T1027`), and anything else is left out. The warning for a newer parent also lists where its sub-techniques go (`Its sub-techniques map to ATT&CK v18 as T1685.001 → T1562.002, T1685.002 → T1562.008, …`), as deploy sends them, so the objective can name the v18 id instead;
- a retired id is sent as the id or ids that replaced it, or left out;
- an id that is not an ATT&CK v18 id Sentinel knows (a typo) is left out.

The ids are de-duplicated, and the parents (and the tactics, when the block sets none) are taken from the ids that are sent. When none can be sent, no `techniques` are sent, and `alert.tactics` is still sent when the block sets it. `alert.techniques` takes ATT&CK v18 ids only ([A technique fails only under the Sentinel block](../troubleshooting.md#a-technique-fails-only-under-configurationssentinelalerttechniques)). The rule's own `techniques` field is not sent. `opentide generate extract sentinel` lists each imported sub-technique in `alert.techniques` in place of its parent, so the rule redeploys with the same ids.

Deploy writes the alert rule with ARM api-version `2025-10-01-preview`, because NRT rules exist only in the preview versions. The stable api-versions do not return `subTechniques`, so a `GET` of the rule with one looks as though the field was dropped: read it with a preview version to see what was sent.
