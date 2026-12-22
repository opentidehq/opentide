**HarfangLab drift compares each kind's own members.** `opentide drift` and the check after a deploy no longer report a Sigma rule or a YARA file as changed when the tenant drops the final newline of its content. A YARA file no longer reports an `enabled` member that the tenant manages itself. A YARA file is now deployed with `block_on_agent` and `quarantine_on_agent` set from its action, as a Sigma rule is, so a block or quarantine on the tenant matches what the rule says (#4208, #4209).

**A member a HarfangLab deploy leaves out is never drift.** If the rule does not set an override, the tenant's value for it is not reported, whatever that value is (#4208).

**Deploy verification stops waiting for a rule that has settled.** If the tenant holds a rule with the same body and the same differences at two reads in a row, the rule is `unverified` right away. Verification no longer re-reads it for the rest of the 30-second window (#4208).
