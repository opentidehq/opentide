#!/usr/bin/env bash
# Breaks a run on purpose, one way per name. break.sh killed | dirty | early-reset | late | key | pull-request
# Works on a copy of the workspace with one machine. Needs the lab up, and snap.sh save 1 for early-reset.
set -uo pipefail
H=$(cd "$(dirname "$0")" && pwd); S=${SIMULATE:-$H/../target/debug/simulate-spike}; D=$(mktemp -d)
export SIMULATION_SSH_KEY=${SIMULATION_SSH_KEY:-/home/user/lab/simkey} LAB_ES_PASSWORD=${LAB_ES_PASSWORD:-labpass1}
P=00000000-0000-4000-8000-0000000000b1
python3 "$H/split.py" "$H/../workspace" "$D"; W=$D/1; "$S" applied --workspace "$W"
run() { "$S" simulate --allow-real-alerts --no-record --workspace "$W" --procedure $P "$@"; }
threat() { python3 - "$W/threats/persistence.yaml" "$1" "$2" <<'P'
import sys; p, a, b = sys.argv[1:]; s = open(p).read(); assert a in s; open(p, "w").write(s.replace(a, b, 1))
P
}
# The logs stop just before the attack and come 75 seconds later.
hold() { threat '    steps:' '    setup: (sudo pkill -STOP auditbeat; sleep 75; sudo pkill -CONT auditbeat) >/dev/null 2>&1 &
    steps:'; }
dirty() { threat 'cleanup: sudo rm -f /etc/cron.d/{{run}}' 'cleanup: "false"'; }
case ${1:-} in
  killed) run --die-after $P; run --steal-lock ;;
  dirty) dirty; run; echo; echo "The next night"; run ;;
  early-reset) hold; dirty; sed -i "s|^seen_as|reset = \"$H/snap.sh load 1\"\nseen_as|; s/^wait.*/wait = \"${WAIT:-110s}\"/" "$W/simulation.toml"; run ;;
  late) hold; sed -i 's/every: 1m, lookback: 2m/every: 30s, lookback: 1m/' "$W/rules/cron-file.yaml"; sed -i 's/^wait.*/wait = "110s"/' "$W/simulation.toml"; run ;;
  key) sed -i "s|^host_key.*|host_key = \"$(cut -d' ' -f1,2 "${LAB:-/home/user/lab}/seed/hostkey2.pub")\"|" "$W/simulation.toml"; run ;;
  pull-request) GITHUB_EVENT_NAME=pull_request run ;;
  *) sed -n 2,3p "$0"; exit 2 ;;
esac
