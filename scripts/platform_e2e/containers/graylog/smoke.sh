#!/usr/bin/env bash
# Drive the real `opentide` binary through a rule's life against the Graylog
# that start.sh brought up, and check each step on the tenant itself through
# vendor/graylog.py (the REST API, never opentide):
#
#   eval "$(bash scripts/platform_e2e/containers/graylog/start.sh 7.2.2)"
#   bash scripts/platform_e2e/containers/graylog/smoke.sh
#
# validate, validate query (offline and --live), deploy --dry-run, deploy,
# confirm (read back from the tenant, `drift`), query, backtest, update,
# tamper (drift must see it, a deploy must undo it), disable, delete, bulk.
#
# Needs the E2E_GRAYLOG_* variables start.sh exports. OPENTIDE names the
# binary (default `opentide`). The workspace is a temporary directory, kept
# when E2E_KEEP=1 (its path is printed). Every step runs even after a failure;
# the summary lists the failed ones and the exit status is 1. Each failed
# step's command, output and, where one applies, the tenant's answer are kept
# in $E2E_EVIDENCE (default: the workspace's `evidence/`).
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$(cd "$here/../../../.." && pwd)"
: "${E2E_GRAYLOG_URL:?run eval \"\$(bash start.sh <version>)\" first}"
: "${E2E_GRAYLOG_TOKEN:?run eval \"\$(bash start.sh <version>)\" first}"
OPENTIDE="${OPENTIDE:-opentide}"
fixtures="$root/tests/fixtures/graylog"
ws="$(mktemp -d "${TMPDIR:-/tmp}/e2e-graylog.XXXXXX")"
evidence="${E2E_EVIDENCE:-$ws/evidence}"
mkdir -p "$evidence"
[ "${E2E_KEEP:-0}" = 1 ] || trap 'rm -rf "$ws"' EXIT
echo "[smoke] workspace $ws, Graylog $E2E_GRAYLOG_VERSION at $E2E_GRAYLOG_URL" >&2

export GRAYLOG_TOKEN="$E2E_GRAYLOG_TOKEN"
export OPENTIDE_REPO_ROOT="$ws"
export NO_COLOR=1
failed=()
passed=0
n=0

# vg <python expression using g (vendor.graylog), env, json>: run it with the
# vendor module and the environment start.sh exported; prints its result.
vg() {
  python3 -I -c '
import json, os, sys
sys.path.insert(0, sys.argv[1])
from vendor import graylog as g
env = dict(os.environ)
exec(sys.argv[2])
' "$root/scripts/platform_e2e" "$1"
}

# jq-less JSON helper: jget <file> <python expression on d>
jget() { python3 -I -c 'import json,sys; d=json.load(open(sys.argv[1])); print(eval(sys.argv[2]))' "$1" "$2"; }

# step <name> <command...>: run it in the workspace, JSON output in
# $evidence/<n>-<name>.json (stdout) and .err; sets $out and $rc.
step() {
  local name="$1"
  shift
  n=$((n + 1))
  out="$evidence/$(printf '%02d' "$n")-$name.json"
  (cd "$ws" && "$@") >"$out" 2>"${out%.json}.err"
  rc=$?
  echo "[smoke] $n $name -> exit $rc" >&2
}

# check <description> <python condition on d, the last step's JSON> [expected exit]
check() {
  local what="$1" cond="$2" want="${3:-0}" ok=1
  [ "$rc" = "$want" ] || { ok=0; what="$what (exit $rc, wanted $want)"; }
  if [ "$ok" = 1 ] && [ -n "$cond" ]; then
    python3 -I -c 'import json,sys; d=json.load(open(sys.argv[1])); sys.exit(0 if eval(sys.argv[2]) else 1)' \
      "$out" "$cond" 2>>"${out%.json}.err" || ok=0
  fi
  verdict "$ok" "$what"
}

# verdict <1|0> <description>
verdict() {
  if [ "$1" = 1 ]; then
    passed=$((passed + 1))
    echo "  ok   $2" >&2
  else
    failed+=("$n: $2")
    echo "  FAIL $2 (evidence: $out)" >&2
  fi
}

# tenant <python condition on r, the vendor's normalised rule (or None)> <description>
tenant() {
  local ref="$1" cond="$2" what="$3" got
  got="$(vg "
r = g.get_rule(env, '$ref', workspace='$ws')
print(json.dumps(r))
" 2>&1)"
  echo "$got" >"$evidence/$(printf '%02d' "$n")-tenant-$ref.json"
  if python3 -I -c 'import json,sys; r=json.loads(sys.argv[1]); sys.exit(0 if eval(sys.argv[2]) else 1)' "$got" "$cond" 2>/dev/null; then
    verdict 1 "tenant: $what"
  else
    out="$evidence/$(printf '%02d' "$n")-tenant-$ref.json"
    verdict 0 "tenant: $what (got: ${got:0:200})"
  fi
}

AGG=00000000-0000-4000-8003-000000000060
FIL=00000000-0000-4000-8003-000000000061
BLK=00000000-0000-4000-8003-000000000062

# ---------------------------------------------------------------- workspace
(
  cd "$ws" && git init -q && git config user.email e2e@example.invalid && git config user.name e2e &&
    "$OPENTIDE" setup repo --platform graylog --yes --name e2e >/dev/null &&
    mkdir -p objects/rules &&
    cp "$fixtures/rule-graylog-aggregation-1.0.yaml" "$fixtures/rule-graylog-filter-1.1.yaml" \
      "$fixtures/block-graylog.yaml" objects/rules/
) || { echo "[smoke] cannot set the workspace up" >&2; exit 2; }
cat >"$ws/.opentide/configurations/platforms/graylog.toml" <<TOML
[platform]
enabled = true
name = "Graylog"
description = "Graylog event definitions (Filter & Aggregation)."

[[tenants]]
name = "graylog-e2e"
description = "The end-to-end tier's container"
strategies = ["PREVIEW", "RELEASE"]
[tenants.setup]
ssl = false
url = "$E2E_GRAYLOG_URL"
token = "\$GRAYLOG_TOKEN"
allow_leading_wildcard = false
streams = ["$E2E_GRAYLOG_STREAM"]
tags = ["managed-by-opentide"]

[tenants.setup.stream_ids]
$E2E_GRAYLOG_STREAM = "$E2E_GRAYLOG_STREAM_ID"

[tenants.setup.notification_ids]
$E2E_GRAYLOG_NOTIFICATION = "$E2E_GRAYLOG_NOTIFICATION_ID"
TOML
(cd "$ws" && git add -A && git commit -qm "e2e: rules" ) >/dev/null 2>&1
# Titles of the three rules: the block's `name`, else the rule's.
T_AGG="Office application spawns obfuscated PowerShell"
T_FIL="mshta remote script"
T_BLK="$(grep '^name:' "$fixtures/block-graylog.yaml" | head -1 | sed 's/^name: *//')"
vg "print(g.delete_all(env, ''))" >/dev/null 2>&1 # a clean slate: our own scope only

# ------------------------------------------------------------------ offline
step validate "$OPENTIDE" --json validate
check "validate: 3 objects, no error" "d['status']=='passed'"
step validate-query "$OPENTIDE" --json validate query --platform graylog
check "validate query (offline engine) passes" "d['status']=='passed'"

# ------------------------------------------------------------------ on the tenant
step validate-live "$OPENTIDE" --json validate query --live --platform graylog
check "validate query --live: Graylog accepts every query" "d['status']=='passed'"
# A query Graylog refuses (a syntax error) must fail the live check.
sed "s/00000000-0000-4000-8003-000000000062/00000000-0000-4000-8003-000000000099/; s/^name: .*/name: e2e broken query/; s/^    query: .*/    query: 'EventID:1 AND (image_lc:'/" \
  "$fixtures/block-graylog.yaml" >"$ws/objects/rules/broken.yaml"
step validate-live-bad "$OPENTIDE" --json validate query --live --platform graylog --file objects/rules/broken.yaml
check "validate query --live refuses a query Graylog rejects" "d['status']!='passed'" 1
rm -f "$ws/objects/rules/broken.yaml"

# ------------------------------------------------------------------ review
step dry-run "$OPENTIDE" --json deploy --dry-run --platform graylog --strategy PREVIEW --all
check "deploy --dry-run: 3 creates, nothing sent" "d['dry_run'] and d['summary']['create']==3"
tenant "$AGG" "r is None" "the dry run created nothing"

# ------------------------------------------------------------------ deploy
step deploy "$OPENTIDE" --json deploy --platform graylog --strategy PREVIEW --all
check "deploy: 3 created" "d['ok'] and d['summary']['create']==3"
for uuid in $AGG $FIL $BLK; do
  [ -f "$ws/.opentide/states/deployment/$uuid.json" ] && verdict 1 "state: $uuid recorded" || verdict 0 "state: $uuid has no deployment state"
done
tenant "$AGG" "r and r['present'] and r['enabled'] and r['name']=='$T_AGG' and r['type']=='aggregation-v1' and 'EventID:1' in r['query']" "the aggregation definition is on the tenant, scheduled"
tenant "$FIL" "r and r['present'] and r['enabled'] and r['name']=='$T_FIL' and r['type']=='aggregation-v1'" "the filter definition is on the tenant, scheduled (Graylog's Filter & Aggregation is aggregation-v1)"
tenant "$BLK" "r and r['present'] and r['enabled'] and r['type']=='aggregation-v1' and r['streams']==['$E2E_GRAYLOG_STREAM_ID']" "the block-only rule is on the tenant, on the sysmon stream"
# The vendor module finds a definition by id, by title, by the recorded state,
# and (7.2+, which tags definitions) by the rule's uuid alone.
step lookups vg "
by_state = g.get_rule(env, '$AGG', workspace='$ws')
by_title = g.get_rule(env, 'x', title='$T_AGG')
by_id = g.get_rule(env, by_state['vendor_id'])
by_uuid = g.get_rule(env, '$AGG')
tagged = tuple(int(p) for p in env['E2E_GRAYLOG_VERSION'].split('.')[:2]) >= (7, 2)
assert by_state and by_title and by_id, 'a lookup failed'
assert by_state['vendor_id'] == by_title['vendor_id'] == by_id['vendor_id']
assert (by_uuid is not None) == tagged, f'tag lookup {by_uuid is not None} on tagged={tagged}'
print('ok')
"
verdict "$([ "$rc" = 0 ] && [ "$(cat "$out")" = ok ] && echo 1 || echo 0)" "vendor lookups by id, title, state and tag agree"
step list-after-deploy vg "print(len(g.list_rules(env, '')))"
verdict "$([ "$(cat "$out")" = 3 ] && echo 1 || echo 0)" "tenant holds exactly 3 definitions of the default scope"

# ------------------------------------------------------------------ confirm
step drift "$OPENTIDE" --json drift --platform graylog
check "drift: nothing drifted after a deploy" "d['ok']"
step redeploy "$OPENTIDE" --json deploy --platform graylog --strategy PREVIEW --all
check "a second deploy updates in place" "d['ok']"
step list-after-redeploy vg "print(len(g.list_rules(env, '')))"
verdict "$([ "$(cat "$out")" = 3 ] && echo 1 || echo 0)" "still exactly 3 definitions after a second deploy"

# ------------------------------------------------------------------ test
step query "$OPENTIDE" --json query --platform graylog --rule "$FIL" --since 24h --limit 20
check "query --rule (filter): the two mshta rows from the tenant" "d['ok'] and d['row_count']>=2"
step query-text "$OPENTIDE" --json query --platform graylog --index "$E2E_GRAYLOG_STREAM" --since 24h 'EventID:1 AND image_lc:/.*\\mshta\.exe/'
check "query (text): the mshta rows" "d['ok'] and d['row_count']>=2"
step backtest "$OPENTIDE" --json backtest --platform graylog --uuid "$FIL" --window 3d
check "backtest the filter rule over 3 whole days" "d['ok'] or d.get('exit_code')==0"

# ------------------------------------------------------------------ update
sed -i 's/^version: 1$/version: 2/; s/^  version: 1$/  version: 2/; s/^    event_limit: 50$/    event_limit: 60/' "$ws/objects/rules/rule-graylog-filter-1.1.yaml"
(cd "$ws" && git commit -qam "update filter" >/dev/null)
step drift-after-edit "$OPENTIDE" --json drift --platform graylog
check "drift: the repository changed, the tenant did not" "d['ok']==False or d.get('exit_code')==1" 1
step update "$OPENTIDE" --json deploy --platform graylog --strategy PREVIEW --all
check "update deploys" "d['ok'] and d['summary']['update']>=1"
tenant "$FIL" "r and r['raw']['config']['event_limit']==60" "the filter's event_limit is 60 on the tenant"
step drift-after-update "$OPENTIDE" --json drift --platform graylog
check "drift: in sync after the update" "d['ok']"

# ------------------------------------------------------------------ tamper
step tamper vg "print(json.dumps(g.tamper(env, '$AGG', 'query', workspace='$ws')))"
verdict "$([ "$rc" = 0 ] && echo 1 || echo 0)" "tamper: the aggregation's query changed behind opentide's back"
step drift-tampered "$OPENTIDE" --json drift --platform graylog
check "drift reports the tampered definition" "d['ok']==False or d.get('exit_code')==1" 1
grep -q "config.query" "$out" && verdict 1 "drift names config.query" || verdict 0 "drift does not name config.query"
step fix-tamper "$OPENTIDE" --json deploy --platform graylog --strategy PREVIEW --all
check "deploy puts the tampered definition back" "d['ok'] and d['summary']['update']>=1"
tenant "$AGG" "r and 'e2e_tampered' not in r['query']" "the tamper is gone"
step drift-after-fix "$OPENTIDE" --json drift --platform graylog
check "drift: in sync again" "d['ok']"

# ------------------------------------------------------------------ disable
sed -i '0,/^    status: STAGING$/s//    status: DISABLED/' "$ws/objects/rules/rule-graylog-aggregation-1.0.yaml"
(cd "$ws" && git commit -qam "disable aggregation" >/dev/null)
step disable "$OPENTIDE" --json deploy --platform graylog --strategy RELEASE --all --keep-deprecated
check "deploy RELEASE disables the DISABLED rule" "d['ok'] and d['summary']['disable']>=1"
tenant "$AGG" "r and r['present'] and not r['enabled']" "the aggregation is present and unscheduled"
step drift-disabled "$OPENTIDE" --json drift --platform graylog --strategy RELEASE
check "drift: a disabled definition is in sync" "d['ok']"

# ------------------------------------------------------------------ delete
sed -i '0,/^    status: DISABLED$/s//    status: REMOVED/' "$ws/objects/rules/rule-graylog-aggregation-1.0.yaml"
(cd "$ws" && git commit -qam "remove aggregation" >/dev/null)
step delete "$OPENTIDE" --json deploy --platform graylog --strategy RELEASE --all --keep-deprecated
check "deploy RELEASE deletes the REMOVED rule" "d['ok'] and d['summary']['delete']>=1"
tenant "$AGG" "r is None" "the aggregation is gone from the tenant"
[ ! -f "$ws/.opentide/states/deployment/$AGG.json" ] && verdict 1 "state: the binding is forgotten" || verdict 0 "state: $AGG still bound after the delete"
step drift-deleted "$OPENTIDE" --json drift --platform graylog --strategy RELEASE
check "drift: nothing lingers" "d['ok']"

# ------------------------------------------------------------------ bulk
# 55 filter rules: past [deployment] max_changed_rules (50), so a deploy must
# refuse until --allow-bulk.
for i in $(seq 1 55); do
  uuid="$(printf '00000000-0000-4000-8003-9%011d' "$i")"
  sed "s/00000000-0000-4000-8003-000000000061/$uuid/; s/^name: .*/name: e2e bulk $i/; s/^    name: mshta remote script/    name: e2e bulk $i/" \
    "$fixtures/rule-graylog-filter-1.1.yaml" >"$ws/objects/rules/bulk-$i.yaml"
done
(cd "$ws" && git add -A && git commit -qm "bulk" >/dev/null)
step bulk-guard "$OPENTIDE" --json deploy --platform graylog --strategy PREVIEW
check "deploy of 55 new rules is stopped by the bulk guard" "d['failure']['code']=='deploy_bulk_refused'" 2
step bulk-count vg "print(len(g.list_rules(env, 'e2e bulk')))"
verdict "$([ "$(cat "$out")" = 0 ] && echo 1 || echo 0)" "the guard sent nothing"
step bulk "$OPENTIDE" --json deploy --platform graylog --strategy PREVIEW --allow-bulk
check "deploy --allow-bulk creates the 55 rules" "d['ok'] and d['summary']['create']>=55"
step bulk-count2 vg "print(len(g.list_rules(env, 'e2e bulk')))"
verdict "$([ "$(cat "$out")" = 55 ] && echo 1 || echo 0)" "tenant holds the 55 bulk definitions"
step bulk-drift "$OPENTIDE" --json drift --platform graylog
check "drift: the bulk is in sync" "d['ok']"

# ------------------------------------------------------------------ clean up
removed="$(vg "print(g.delete_all(env, ''))" 2>&1)"
echo "[smoke] cleaned up $removed definitions" >&2

echo >&2
echo "[smoke] Graylog $E2E_GRAYLOG_VERSION: $passed passed, ${#failed[@]} failed" >&2
for f in "${failed[@]}"; do echo "  FAILED $f" >&2; done
[ "${#failed[@]}" = 0 ]
