---
title: Vocabulary upstream ingest
description: Weekly ATT&CK and MISP actor ingest and per-key versioning via CI PRs. Schema pins never move here.
---

# Vocabulary upstream ingest

opentide regenerates MITRE ATT&CK techniques (plus groups, mitigations, and
datasources) and MISP threat actors from upstream, versions each key per
[RFC 0003](https://github.com/opentidehq/specifications/blob/main/rfcs/0003-per-key-vocabulary-versioning.md),
and opens pull requests. **Merging those PRs is the release gate.** Schema pins
never move in this automation: see [Pin policy](#pin-policy).

## What runs

[`.github/workflows/vocab-upstream.yml`](../../.github/workflows/vocab-upstream.yml)
on Mondays and on `workflow_dispatch`. A change made in specifications by anyone else comes here
by itself: [see below](#a-change-merged-in-specifications).

1. Fetch the latest MITRE ATT&CK STIX release (`enterprise`, `mobile`, `ics`).
2. Fetch MISP `threat-actor.json` from the galaxy URL in
   [`src/opentide/data/configurations/resources.toml`](../../src/opentide/data/configurations/resources.toml).
3. Merge into canonical TOML under [opentidehq/specifications](https://github.com/opentidehq/specifications)
   `vocabularies/`, then regenerate its `vocabularies/index.json`
   (`scripts/vocabulary_index.py` there): specifications' CI fails on a stale index.
4. Report the contracts new keys opened (`actors::1.2`) as unpinned, in both PR bodies.
5. Open a specifications PR, then an opentide PR (bundle + lockfile).

### Two-repo PR order

1. **specifications** (`chore/vocab-upstream` → `main`) — canonical `vocabularies/`.
2. **opentide** (`chore/vocab-upstream` → `development`) — bundled `src/opentide/data/vocabulary/` and `data/specifications.lock.json` (and `src/opentide/data/pins/` when specifications `main` changed a pin table since the last sync).

Merge specifications first: opentide CI checks the bundle against the specifications commit the lockfile records, which must be on specifications `main`, so the opentide PR fails until the specifications PR is in. After that merge, run this workflow again: it refreshes the opentide PR, and its lockfile then names the [specifications tag](#the-specifications-tag-in-the-lockfile). Nothing auto-merges. `workflow_dispatch` can re-run while a PR is open (`ignore-open-pr`, default true); scheduled runs skip when an ingest PR is already open. After those PRs merge, the next run force-pushes the same `chore/vocab-upstream` heads and opens **new** PRs. Create uses `gh pr list --state open` so a merged cycle is not treated as an existing PR.

### A change merged in specifications

Its CI starts [`specifications.yml`](../../.github/workflows/specifications.yml) here once a merge on
its `main` that touches `vocabularies/`, `schemas/pins/` or `specs/platforms/` is tagged. That job
([`specifications_sync.py`](../../scripts/ci/specifications_sync.py)) runs `cargo xtask vocab sync` and
`cargo xtask spec-fields`, and keeps **one** pull request, `chore/specifications` to `development`:

- It holds the synced bundle and lockfile, and lists the specifications' commits and the field
  descriptions left to change. Its CI shows what else the change needs, such as a snapshot.
- Finish it on its branch. From the first commit that is not the job's own, the job leaves the branch
  alone, and only its description follows the next merges.
- A sync made in another pull request closes it when that one merges.
- It never merges by itself. CI compares with the commit the lockfile records, so nothing else waits
  for it.

No schedule. The job compares the whole state, so the next merge makes up for a start that failed;
`workflow_dispatch` runs it by hand.

### The specifications tag in the lockfile

`data/specifications.lock.json` records the specifications commit
(`specifications_git_sha`) and the `spec-YYYY.MM.DD.N` tag on it
(`specifications_tag`), or `null` when no tag names what was synced
([rules](../../scripts/build/README.md#the-specifications-tag)). It says which
specifications state the bundled vocabularies and pins came from, so two opentide
releases can be compared (`git diff <tag> <tag>` in specifications). It does not
claim that opentide implements every spec of that state.

A run that ingests something new syncs from its own unmerged specifications
commit, so its opentide PR records `null`. specifications tags the merge. After it,
run the workflow again with `workflow_dispatch`: the ingest finds nothing new, the sync
reads the tagged `main`, and the opentide PR's lockfile gets the tag. When the tip of
`main` has no tag (its last change was a proposal, for example), sync locally from a checkout of the tag.

Local equivalent:

```bash
export OPENTIDE_SPECIFICATIONS_ROOT=/path/to/specifications
cargo xtask vocab ingest --check
cargo xtask vocab ingest --apply
python3 "$OPENTIDE_SPECIFICATIONS_ROOT/scripts/vocabulary_index.py"
```

Details and bump rules: [`scripts/vocabulary/README.md`](../../scripts/vocabulary/README.md).

## Secrets

The workflows need a GitHub App (`GH_APP_ID`, `GH_APP_KEY`) installed on
**both** `opentidehq/opentide` and `opentidehq/specifications` with `contents`
and `pull-requests`: the ingest opens the specs PR with it, and specifications'
CI starts `specifications.yml` with it, so both repositories hold the secrets. Without the App, only a
public clone of specifications is used and the specs PR step is skipped.

## What is pinned

RFC 0003 pins map **schema fields** to vocab contracts (`field::M.m`). They do not pin vocab files by themselves. Ingest reports new contracts only for vocab fields that already appear as pin values.

| Vocab | Schema pin | Role |
|-------|------------|------|
| `att&ck` | `threat.mitre_attack`, `objective.mitre_attack`, `rule.techniques` | Live technique lists |
| `actors` | `threat.actors.name` | Live actor `name` (ATT&CK intrusion-sets + MISP) |
| `datasources` | `objective.signals.data.logsources` | Live logsource lists |
| `att&ck.groups` | none | MITRE catalog only |
| `mitigations` | none | MITRE catalog only (name-keyed; duplicate MITRE ids) |

ATT&CK groups **are** version-gated on threat objects through `threat.actors.name` → `actors::*`. The ingest merges STIX intrusion-sets (G-ids) into `actors`. The separate `att&ck.groups` file is a MITRE-only catalog; `ThreatBody` has no `groups` field, so a pin such as `"threat.groups" = "att&ck.groups::1.0"` would be unused.

`response.responders` on rules is deliberately not pinned. The team that handles a rule's alerts is per-organisation configuration, not a canonical vocabulary: the shipped `responders` vocabulary was empty, so every authored value failed validation and no instance could fix it ([#507](https://github.com/opentidehq/opentide/issues/507)). An instance declares its teams in `[[responders]]` in `deployment.toml`, and `[deployment] default_responders` fills the field for a rule that names none.

Notes like this one live here, not in the pin files: sync replaces a bundled pin file whole when its tables drift, comments included.

## Pin policy

**A shipped schema revision never changes the contracts it pins.** Moving a pin
changes what that revision accepts under objects already authored against it, so
it is a new schema revision ([versioning](https://github.com/opentidehq/specifications/blob/main/specs/versioning.md),
[RFC 0003](https://github.com/opentidehq/specifications/blob/main/rfcs/0003-per-key-vocabulary-versioning.md)
worked example).

- Existing objects keep validating: disappeared ATT&CK/MISP ids stay in the
  current major (`removed = 2.0`).
- New techniques and actors land at the next minor (for example `actors::1.2`).
  That contract exists in the vocabulary, but no shipped revision pins it, so its
  new keys do not validate yet.
- Adopting it is a deliberate change: a new revision (`threat::1.1`) with its
  own spec file, `["threat::1.1"]` pin table and fixture in specifications, and a
  registered model in opentide (`schema_registry`), as `rule::1.1` was added.
  Authors move objects to it one at a time.

The ingest does not write `schemas/pins/`. Batch adoption: one revision can pin
contracts from several ingests, since contracts are cumulative (`actors::1.3`
includes every `actors::1.2` key).

The bundled pins must match `specifications/schemas/pins/` table by table,
including revisions opentide does not ship yet (`objective::1.1`). Such a table
is unused until opentide registers that schema. When an opentide PR changes
bundled vocabularies, pins, the lockfile or the sync (`xtask/src/vocab/sync.rs`), CI compares them
with the specifications commit the lockfile records and fails on drift. A pin change made only
in specifications arrives through the next ingest's opentide PR. See
[`scripts/build/README.md`](../../scripts/build/README.md).
