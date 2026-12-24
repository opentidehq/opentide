# Spike: threat simulation (RFC 0052)

A small, working `opentide simulate`, to find out what [RFC 0052](https://github.com/opentidehq/specifications/blob/main/rfcs/0052-threat-simulation.md)
gets wrong before anyone builds it. It is an exploration: not in opentide's Cargo workspace, not shipped, not for merging.

It attacks test machines over SSH, waits for their logs in Elastic, runs the rules' queries over the windows
their schedules would have read, and says what each rule did. It works on real virtual machines and real logs.

## The lab

`lab/up.sh` starts it on one Linux host, without KVM: Elasticsearch in Docker and three Ubuntu 24.04 machines under
QEMU, each with SSH, the kernel's audit log and Auditbeat. `linux-lab-01` and `linux-lab-02` are the range.
`srv-prod-01` is a server outside it.

```bash
lab/up.sh                       # prints the host keys for workspace/simulation.toml; about 8 minutes without KVM
lab/snap.sh save 1              # a snapshot to reset to
export SIMULATION_SSH_KEY=/home/user/lab/simkey LAB_ES_PASSWORD=labpass1    # a password of this lab only
cargo build; alias sim=target/debug/simulate-spike
sim generate; sim validate; sim applied      # the range's exclusion; `applied` stands in for the deploy
sim identify                                 # what the logs call each machine
sim simulate --plan                          # `real_alerts = "avoid"`: one rule keeps every machine out
sim simulate --allow-real-alerts
lab/break.sh killed                          # also: dirty, early-reset, late, key, pull-request
python3 lab/alerts.py create workspace target/debug/simulate-spike    # needs Kibana; the same rules as real detection rules
```

| Path | What it is |
|------|------------|
| `src/contracts.rs` | The code that was proved with Verus for the RFC, unchanged. The gate, the results and the plan here are those functions |
| `src/night.rs` | Plan, checks, quiet run, attacks side by side, cleanup, the wait |
| `src/judge.rs` | The windows, which matches count, the results |
| `src/range.rs` | The generated exclusion |
| `workspace/` | 3 threats with 9 procedures, 9 rules (ES\|QL, EQL, Lucene), some wrong on purpose |
| `sample/` | The output of one night |

## What held

- **The results agree with real alerts.** The 9 rules also ran in Kibana 9.2 as real detection rules, during a night
  and while the same attacks ran on `srv-prod-01`. The rules that the simulation called "Caught" raised alerts for the
  test machine. Those it called "Missed" and "Excluded" raised none.
- **The range's exclusion works.** With it, no rule that can take it alerted on a test machine, and every alert on
  `srv-prod-01` stayed. The rule that maps no host alerted anyway, as the RFC says.
- **The proved functions run as they are**, compiled by the normal compiler.
- **SSH and a shell are enough**: no agent on the machine, one connection per machine, a folder per unit.
- **After a killed job** the next run found the folder and ran the cleanup that was in it.
- **Late logs**: held back for 75 seconds, a match became "Too late" for a rule that looks back one minute.
- **Cost**: a night of 6 units took about 2 to 3 minutes, of which 260 queries took 4 seconds.

## What the RFC has wrong or leaves out

1. **A reset can destroy the evidence.** The RFC resets right after a failed cleanup. Logs that had not left the machine
   were lost with it, and a good rule got "Trace not seen". Here the reset now waits for a marker first.
   When that does not arrive, the result is "Cannot check".
2. **A dirty machine passed.** A failed cleanup without a reset still ended in `passed` and exit code 0, because the
   proved `outcome` looks only at results. The next night then refused the machine.
3. **Two machines have two clocks.** The lab's were 3.9 seconds apart, and the trace on the second machine was
   reported as not seen. Times must be converted for each machine, not only for the main one.
4. **The first clock reading was wrong by up to 5 seconds**, because it included opening the connection. It must be
   taken over an open one, and again after a reset: restoring a snapshot moved the clock.
5. **A command must go in through stdin.** Sent as an argument, its text and the run's id were in the logged command line of the shell around it, so a rule
   that only searches for text would match the runner instead of the attack. The RFC does not say how to send it.

## What it costs a user

- **`avoid` can empty the night.** One rule without a host (`account-count.yaml`) kept both machines out: 0 of 6 units ran.
  The message names the rule and the line to change, but without changing that rule the only way round is to allow
  every such alert on the machine. Accepting one named rule would be narrower.
- **`|| true` hides a failed attack.** The sign-in to a machine that could not be reached did not fail. Only the trace showed it.
- **A shared `simulator` account can't identify a machine.** `identify` refused it, because `srv-prod-01` has it too.

## What this did not try

Windows and PowerShell, `connect`, any platform but Elastic, more than two machines, and delays longer than two minutes.
Emulated machines are slow, so the times say little about real ones.
