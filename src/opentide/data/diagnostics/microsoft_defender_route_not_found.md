# microsoft_defender_route_not_found

Graph answered `404` to a Microsoft Defender rule call, but not with its own not-found for the rule, so the rule was not read as gone or absent and nothing was written.

Severity: error. Reported by `opentide deploy` on a `microsoft_defender` tenant (microsoft-defender-1.0, 1.11): a `DELETE` (a `REMOVED` rule, or `--prune`), or a `DISABLEMENT`'s `GET` or `PATCH`, of `{base}/opentide-<uuid>` was answered `404`. `opentide deploy retire-staging` never shows this code: a staging copy's `DELETE` answered the same way is `staging_retire_failed`, whose message is this one's. Only a JSON body whose `error.message` names the rule id, and not its path `/opentide-<uuid>`, is Graph's not-found for the rule. Any other `404` (an empty body, an HTML page, or a message that echoes the request URI, such as ASP.NET's `No HTTP resource was found that matches the request URI '…'`) is a route's: a proxy, a wrong base URL or an API version Graph does not serve there. Behind it the rule may still run, so the rule fails on that tenant instead of being skipped. A staging copy's binding is kept for the next run.

## Example

```text
microsoft_defender_route_not_found: Graph refused to delete detection rule opentide-00000000-0000-4000-8003-0000000000d5 on tenant contoso: HTTP 404 (No HTTP resource was found that matches the request URI 'https://graph.microsoft.com/beta/security/rules/detectionRules/opentide-00000000-0000-4000-8003-0000000000d5'.); the answer is not Graph's JSON not-found naming the rule, so it is the route's: the rule is kept
```

## How to fix

Check what answers the tenant's Graph requests: a proxy in front of `graph.microsoft.com` that rewrites or blocks the path, or a network that serves its own `404` page. Run the deploy again once Graph itself answers; a rule that is really gone then reads as skipped.
