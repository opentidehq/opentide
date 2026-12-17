#!/usr/bin/env bash
# Prove opentide works against the Splunk container start.sh brought up: a
# temporary workspace with three saved-search rules, taken through validate,
# validate query --live, deploy --dry-run, deploy, a read back from splunkd,
# drift, query, backtest, an update, a tamper, a disable and a delete.
#
#   eval "$(bash scripts/platform_e2e/containers/splunk/start.sh 10.6.1)"
#   bash scripts/platform_e2e/containers/splunk/smoke.sh
#
# Environment: OPENTIDE (the binary, default `opentide`), SMOKE_DIR (where the
# workspace and the step logs go, default a new temporary directory, kept).
# Exit 0 when every step passed. A failing step may be a product bug: its log
# (`<dir>/logs/NN-*.log` and `.out`) holds the command, the output and the exit
# status; run it again with `--debug` for the requests.
set -euo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
# shellcheck source=../common.sh
. "$here/../common.sh"

: "${E2E_SPLUNK_BASE:?run start.sh first and eval its output}"
opentide="${OPENTIDE:-opentide}"
vendor="python3 -I $here/../../vendor/cli.py splunk"
dir="${SMOKE_DIR:-$(mktemp -d "${TMPDIR:-/tmp}/e2e-splunk-smoke.XXXXXX")}"
ws="$dir/ws"
smoke_init "$dir/logs"
log "workspace $ws"

A=e2e00000-0000-4000-8000-0000000000b1 # PowerShell
B=e2e00000-0000-4000-8000-0000000000b2 # cmd.exe with stats
C=e2e00000-0000-4000-8000-0000000000b3 # notepad.exe

cleanup() { $vendor delete-all "E2E smoke" >/dev/null 2>&1 || true; }
trap cleanup EXIT

# ---- the workspace -----------------------------------------------------------
mkdir -p "$ws"
cd "$ws"
git init -q -b main .
git config user.email e2e@example.invalid
git config user.name e2e
$opentide setup repo -C . --name e2e --org e2e --platform splunk --yes >/dev/null 2>&1
cat >.opentide/configurations/platforms/splunk.toml <<'TOML'
[platform]
enabled = true
name = "Splunk Enterprise"

[[tenants]]
name = "e2e"
strategies = ["PREVIEW", "RELEASE"]
[tenants.setup]
ssl = false
url = "$E2E_SPLUNK_URL"
port = "$E2E_SPLUNK_PORT"
token = "$E2E_SPLUNK_TOKEN"
app = "$E2E_SPLUNK_APP"
TOML

# rule <file> <name> <uuid> <status> <version> <severity> <query>
rule() {
  cat >"objects/rules/$1.yaml" <<YAML
name: $2
metadata:
  uuid: $3
  schema: rule::1.1
  version: $5
  created: 2026-12-17
  modified: 2026-12-17
  tlp: clear
description: $2 (platform end-to-end smoke).
response:
  alert_severity: $6
configurations:
  splunk:
    status: $4
    query: $7
    scheduling:
      schedule:
        cron: "*/5 * * * *"
      timerange:
        earliest: -1h
        latest: now
YAML
}
q_a='index=e2e EventCode=4688 NewProcessName=powershell.exe'
q_b='index=e2e EventCode=4688 NewProcessName=cmd.exe | stats count by host'
q_c='index=e2e EventCode=4688 NewProcessName=notepad.exe'
rule e2e-powershell "E2E smoke powershell" $A PRODUCTION 1 High "$q_a"
rule e2e-cmd "E2E smoke cmd" $B PRODUCTION 1 Medium "$q_b"
rule e2e-notepad "E2E smoke notepad" $C PRODUCTION 1 Informational "$q_c"
git add -A
git commit -qm "e2e rules"

DEPLOY="$opentide --json deploy --strategy RELEASE --all --keep-deprecated"

# ---- review -------------------------------------------------------------------
step "validate (offline)" $opentide --json validate
check "validate: ok" 'd["ok"]'
step "validate query --live" $opentide --json validate query --platform splunk --live
check "validate query --live: 3 queries, none rejected" 'd["ok"] and d.get("queries_validated") == 3 and not d.get("queries_rejected")'
step "deploy --dry-run" $opentide --json deploy --strategy RELEASE --all --dry-run
check "dry run plans the 3 rules" 'sorted(d["plan"]["splunk"]) == sorted(["'$A'", "'$B'", "'$C'"]) and d["dry_run"]'
# nothing is deployed yet: exit 1, every rule missing
step_rc "drift before deploy reports them missing (exit 1)" 1 $opentide --json drift
check "drift before deploy: 3 missing" 'd["summary"]["missing"] == 3'

# ---- deploy and confirm ----------------------------------------------------------
step "deploy" $DEPLOY
# Splunk's saved searches are written whether or not they exist: "upsert".
check "deploy: 3 written" '[r["action"] for r in d["results"]].count("upsert") == 3 and all(r["status"] == "deployed" for r in d["results"])'
step "tenant has A" $vendor get $A
check "tenant A: enabled, query, severity 5 (High)" 'd["present"] and d["enabled"] and d["query"] == "'"$q_a"'" and str(d["severity"]) == "5" and d["name"] == "E2E smoke powershell"'
step "tenant has B" $vendor get $B
check "tenant B: stats query, severity 4 (Medium)" 'd["enabled"] and "stats count by host" in d["query"] and str(d["severity"]) == "4"'
step "tenant has C" $vendor get $C
check "tenant C: severity 2 (Informational)" 'd["enabled"] and str(d["severity"]) == "2"'
step "drift after deploy" $opentide --json drift
check "drift: 3 in sync" 'd["summary"]["in_sync"] == 3 and d["summary"]["drifted"] == 0'
step "redeploy is idempotent" $DEPLOY
check "redeploy: nothing changed" 'all(r["action"] == "unchanged" for r in d["results"])'

# ---- test: query, backtest ------------------------------------------------------------
step "query spl" $opentide --json query --platform splunk 'index=e2e EventCode=4688 | stats count by NewProcessName' --since 7d
check "query spl: 3 process names" 'd["ok"] and sum(len(t.get("rows", [])) for t in d["results"]) == 3'
step "query --rule" $opentide --json query --platform splunk --rule $A --since 7d
check "query --rule: rows" 'd["ok"] and sum(len(t.get("rows", [])) for t in d["results"]) >= 3'
step "backtest --plan" $opentide backtest --uuid $A --plan
step "backtest" $opentide --json backtest --uuid $A --uuid $B --uuid $C --window 2d
check "backtest: 3 measured, alerts raised" 'd["ok"] and len(d["results"]) == 3 and any(r["alerts"] > 0 for r in d["results"])'

# ---- update ------------------------------------------------------------------------------
rule e2e-powershell "E2E smoke powershell" $A PRODUCTION 2 High "$q_a SubjectUserName=alice"
git commit -qam "update the powershell rule"
step_rc "drift sees the edited file (exit 1)" 1 $opentide --json drift
check "drift: A drifted before the update" 'd["summary"]["drifted"] == 1'
step "deploy the update" $DEPLOY
check "update: one rule updated" '[r["action"] for r in d["results"]].count("upsert") == 1'
step "tenant has the new query" $vendor get $A
check "tenant A: new query" '"alice" in d["query"]'
step "drift after update" $opentide --json drift
check "drift after update: in sync" 'd["summary"]["in_sync"] == 3'

# ---- tamper ----------------------------------------------------------------------------------
step "tamper: severity changed on the tenant" $vendor tamper $A severity
step_rc "drift catches the tamper (exit 1)" 1 $opentide --json drift
check "drift: A drifted" 'd["summary"]["drifted"] == 1 and "'$A'" in json.dumps(d["findings"])'
step "deploy puts it back" $DEPLOY
check "repair: one rule updated" '[r["action"] for r in d["results"]].count("upsert") == 1'
step "tenant severity restored" $vendor get $A
check "tenant A: severity 5 again" 'str(d["severity"]) == "5"'
step "tamper: the search changed on the tenant" $vendor tamper $A query
step_rc "drift catches the changed search (exit 1)" 1 $opentide --json drift
step "deploy restores the search" $DEPLOY
step "tenant search restored" $vendor get $A
check "tenant A: query as authored" '"head 1000" not in d["query"]'
step "drift after repair" $opentide --json drift
check "drift after repair: in sync" 'd["summary"]["in_sync"] == 3'

# ---- disable and delete -------------------------------------------------------------------------
rule e2e-cmd "E2E smoke cmd" $B DISABLED 2 Medium "$q_b"
git commit -qam "disable the cmd rule"
step "deploy the disable" $DEPLOY
check "disable: one rule disabled" '[r["action"] for r in d["results"]].count("disable") == 1'
step "tenant B is disabled" $vendor get $B
check "tenant B: present, not enabled" 'd["present"] and not d["enabled"]'
step "drift after disable" $opentide --json drift
check "drift after disable: in sync" 'd["summary"]["drifted"] == 0 and d["summary"]["in_sync"] == 3'
rule e2e-notepad "E2E smoke notepad" $C REMOVED 2 Informational "$q_c"
git commit -qam "remove the notepad rule"
step "deploy the delete" $DEPLOY
check "delete: one rule deleted" '[r["action"] for r in d["results"]].count("delete") == 1'
step_rc "tenant C is gone" 3 $vendor get $C
step "drift after delete" $opentide --json drift
check "drift after delete: no drift" 'd["summary"]["drifted"] == 0 and d["summary"]["missing"] == 0 and d["summary"]["lingering"] == 0'

# ---- clean up ---------------------------------------------------------------------------------------
step "vendor delete-all" $vendor delete-all "E2E smoke"
step "tenant holds no e2e saved search" $vendor list "E2E smoke"
check "no saved search left" 'd == []'

smoke_summary
