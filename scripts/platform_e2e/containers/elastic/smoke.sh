#!/usr/bin/env bash
# Prove opentide works against the Elastic container start.sh brought up: a
# temporary workspace with three rules (Kibana KQL, ES|QL, EQL), taken through
# validate, validate query --live, deploy --dry-run, deploy, a read back from
# Kibana, drift, query, backtest, an update, a tamper, a disable and a delete.
#
#   eval "$(bash scripts/platform_e2e/containers/elastic/start.sh 9.5.6)"
#   bash scripts/platform_e2e/containers/elastic/smoke.sh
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

: "${E2E_ELASTIC_KIBANA_URL:?run start.sh first and eval its output}"
opentide="${OPENTIDE:-opentide}"
vendor="python3 -I $here/../../vendor/cli.py elastic"
dir="${SMOKE_DIR:-$(mktemp -d "${TMPDIR:-/tmp}/e2e-elastic-smoke.XXXXXX")}"
ws="$dir/ws"
smoke_init "$dir/logs"
log "workspace $ws"

A=e2e00000-0000-4000-8000-0000000000a1 # Kibana KQL
B=e2e00000-0000-4000-8000-0000000000a2 # ES|QL
C=e2e00000-0000-4000-8000-0000000000a3 # EQL

cleanup() { $vendor delete-all e2e00000 >/dev/null 2>&1 || true; }
trap cleanup EXIT

# ---- the workspace -----------------------------------------------------------
mkdir -p "$ws"
cd "$ws"
git init -q -b main .
git config user.email e2e@example.invalid
git config user.name e2e
$opentide setup repo -C . --name e2e --org e2e --platform elastic --yes >/dev/null 2>&1
cat >.opentide/configurations/platforms/elastic.toml <<'EOF'
[platform]
enabled = true
name = "Elastic Security"

[[tenants]]
name = "e2e"
strategies = ["PREVIEW", "RELEASE"]
[tenants.setup]
ssl = false
url = "$E2E_ELASTIC_KIBANA_URL"
elasticsearch_url = "$E2E_ELASTIC_ES_URL"
api_key = "$E2E_ELASTIC_API_KEY"
space = "$E2E_ELASTIC_SPACE"
index = ["logs-*"]
EOF

# rule <file> <name> <uuid> <status> <version> <type> <language-line> <index-lines> <query>
rule() {
  cat >"objects/rules/$1.yaml" <<EOF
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
  alert_severity: High
configurations:
  elastic:
    status: $4
    type: $6
$7    query: |
      $9
$8    scheduling:
      interval: 5m
      lookback: 1h
EOF
}
index_lines=$'    index:\n      - logs-*\n'
q_kuery='process.name: "powershell.exe"'
q_esql='FROM logs-* METADATA _id, _version, _index | WHERE process.name == "cmd.exe"'
q_eql='process where process.name == "cmd.exe"'
rule e2e-kuery "E2E smoke kuery" $A PRODUCTION 1 query $'    language: kuery\n' "$index_lines" "$q_kuery"
rule e2e-esql "E2E smoke esql" $B PRODUCTION 1 esql "" "" "$q_esql"
rule e2e-eql "E2E smoke eql" $C PRODUCTION 1 eql "" "$index_lines" "$q_eql"
git add -A
git commit -qm "e2e rules"

DEPLOY="$opentide --json deploy --strategy RELEASE --all --keep-deprecated"

# ---- review -------------------------------------------------------------------
step "validate (offline)" $opentide --json validate
check "validate: ok" 'd["ok"]'
step "validate query --live" $opentide --json validate query --platform elastic --live
check "validate query --live: 3 queries, none rejected" 'd["ok"] and d.get("queries_validated") == 3 and not d.get("queries_rejected")'
step "deploy --dry-run" $opentide --json deploy --strategy RELEASE --all --dry-run
check "dry run plans the 3 rules" 'sorted(d["plan"]["elastic"]) == sorted(["'$A'", "'$B'", "'$C'"]) and d["dry_run"]'
# nothing is deployed yet: exit 1, every rule missing
step_rc "drift before deploy reports them missing (exit 1)" 1 $opentide --json drift
check "drift before deploy: 3 missing" 'd["summary"]["missing"] == 3'

# ---- deploy and confirm ----------------------------------------------------------
step "deploy" $DEPLOY
check "deploy: 3 created" '[r["action"] for r in d["results"]].count("create") == 3 and all(r["status"] == "deployed" for r in d["results"])'
for uuid in $A $B $C; do
  step "tenant has $uuid" $vendor get $uuid
  check "tenant rule $uuid is enabled with its name" 'd["present"] and d["enabled"] and d["name"].startswith("E2E smoke")'
done
step "tenant has A" $vendor get $A
check "tenant A: kuery query and severity" '"powershell.exe" in d["query"] and d["severity"] == "high" and d["language"] == "kuery"'
step "tenant has B" $vendor get $B
check "tenant B: esql" 'd["type"] == "esql" and "cmd.exe" in d["query"]'
step "tenant has C" $vendor get $C
check "tenant C: eql" 'd["type"] == "eql" and "cmd.exe" in d["query"]'
step "drift after deploy" $opentide --json drift
check "drift: 3 in sync" 'd["summary"]["in_sync"] == 3 and d["summary"]["drifted"] == 0'
step "redeploy is idempotent" $DEPLOY
check "redeploy: nothing changed" 'all(r["action"] == "unchanged" for r in d["results"])'

# ---- test: query, backtest ------------------------------------------------------------
step "query esql" $opentide --json query --platform elastic --language esql 'FROM logs-* | WHERE process.name == "powershell.exe" | KEEP @timestamp, process.name'
check "query esql: rows" 'd["ok"] and sum(len(t.get("rows", [])) for t in d["results"]) >= 3'
step "query eql" $opentide --json query --platform elastic --language eql --index 'logs-*' 'process where process.name == "cmd.exe"'
check "query eql: ok" 'd["ok"]'
step "query lucene" $opentide --json query --platform elastic --language lucene --index 'logs-*' 'process.name:"notepad.exe"'
check "query lucene: ok" 'd["ok"]'
step "query --rule (kuery preview)" $opentide --json query --platform elastic --rule $A --since 1h
check "query --rule: ok" 'd["ok"]'
step "query --rule (esql)" $opentide --json query --platform elastic --rule $B --since 7d
check "query --rule esql: ok" 'd["ok"]'
step "backtest --plan" $opentide backtest --uuid $A --plan
step "backtest" $opentide --json backtest --uuid $A --uuid $B --uuid $C --window 2d
check "backtest: 3 measured, the KQL rule raised alerts" 'd["ok"] and len(d["results"]) == 3 and any(r["alerts"] > 0 for r in d["results"])'

# ---- update ------------------------------------------------------------------------------
rule e2e-kuery "E2E smoke kuery" $A PRODUCTION 2 query $'    language: kuery\n' "$index_lines" 'process.name: "powershell.exe" and user.name: "alice"'
git commit -qam "update the kuery rule"
step_rc "drift sees the edited file (exit 1)" 1 $opentide --json drift
check "drift: A drifted before the update" 'd["summary"]["drifted"] == 1'
step "deploy the update" $DEPLOY
check "update: one rule updated" '[r["action"] for r in d["results"]].count("update") == 1'
step "tenant has the new query" $vendor get $A
check "tenant A: new query" '"alice" in d["query"]'
step "drift after update" $opentide --json drift
check "drift after update: in sync" 'd["summary"]["in_sync"] == 3'

# ---- tamper ----------------------------------------------------------------------------------
step "tamper: severity changed on the tenant" $vendor tamper $A severity
step_rc "drift catches the tamper (exit 1)" 1 $opentide --json drift
check "drift: A drifted" 'd["summary"]["drifted"] == 1 and any(f.get("uuid", f.get("id", "")) == "'$A'" or "'$A'" in json.dumps(f) for f in d["findings"])'
step "deploy puts it back" $DEPLOY
check "repair: one rule updated" '[r["action"] for r in d["results"]].count("update") == 1'
step "tenant severity restored" $vendor get $A
check "tenant A: severity high again" 'd["severity"] == "high"'
step "drift after repair" $opentide --json drift
check "drift after repair: in sync" 'd["summary"]["in_sync"] == 3'

# ---- disable and delete -------------------------------------------------------------------------
rule e2e-esql "E2E smoke esql" $B DISABLED 2 esql "" "" "$q_esql"
git commit -qam "disable the esql rule"
step "deploy the disable" $DEPLOY
check "disable: one rule disabled" '[r["action"] for r in d["results"]].count("disable") == 1'
step "tenant B is disabled" $vendor get $B
check "tenant B: present, not enabled" 'd["present"] and not d["enabled"]'
step "drift after disable" $opentide --json drift
check "drift after disable: in sync" 'd["summary"]["drifted"] == 0 and d["summary"]["in_sync"] == 3'
rule e2e-eql "E2E smoke eql" $C REMOVED 2 eql "" "$index_lines" "$q_eql"
git commit -qam "remove the eql rule"
step "deploy the delete" $DEPLOY
check "delete: one rule deleted" '[r["action"] for r in d["results"]].count("delete") == 1'
step_rc "tenant C is gone" 3 $vendor get $C
step "drift after delete" $opentide --json drift
check "drift after delete: no drift" 'd["summary"]["drifted"] == 0 and d["summary"]["missing"] == 0 and d["summary"]["lingering"] == 0'

# ---- clean up ---------------------------------------------------------------------------------------
step "vendor delete-all" $vendor delete-all e2e00000
step "tenant holds no e2e rule" $vendor list e2e00000
check "no rule left" 'd == []'

smoke_summary
