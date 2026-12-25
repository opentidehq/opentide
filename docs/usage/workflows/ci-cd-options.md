---
title: Customise the pipeline
description: Your own jobs, proxies, slow tenants, annotations and documentation in the generated pipeline.
---

# Customise the pipeline

## Your own jobs: the user-owned region

Every generated pipeline ends its jobs with an empty region:

```yaml
  # Your own jobs between the markers below survive `opentide setup ci github --yes`;
  # opentide replaces everything else in this file.
  # opentide:user-begin
  # opentide:user-end
```

(GitHub's `jobs:` at two spaces, GitLab's top level at none, Azure's `stages:` at two spaces, where a stage of your own goes.) Put jobs (on Azure, stages) of your own between the markers, at the indentation of the pipeline's own. A regenerate copies what is between them from the old file verbatim, so `opentide setup ci <provider> --yes` no longer removes them, and they are not named in the warning about dropped jobs. Everything outside the markers is still replaced. A file whose markers cannot be read (an end marker missing, a second region, a marker line inside a `run: |` block) is not replaced: `setup ci` keeps it as it is and writes nothing, as it does for a file that is not opentide's, and warns (`--plan` lists it as `skip`; `--stdout` still prints, with no region). A pipeline written before the region existed has none: add the two marker lines **around your jobs first** (at the end of the pipeline's jobs, at their indentation), then regenerate. Regenerating first replaces your jobs, and the warning names what it dropped.

## Skipping deploys for a catalogue-wide change

A migration, a bulk rename or a reformat changes every rule file. Its pull or merge request would staging-deploy every rule that maps to `PREVIEW` and live-check every query, and its merge would promote every such rule and redeploy the catalogue. Mark the change instead, and the generated pipeline runs no live query check, no deploy and no share for it; object validation, `lint`, `generate`, the documentation and the inflight shards still run:

| CI | Pull or merge request | Default branch, after the merge |
|----|-----------------------|---------------------------------|
| GitLab | `[skip deploy]` in the merge request title or in its latest commit message, or the label `skip-deploy` | `[skip deploy]` in the pushed commit's message |
| GitHub | `[skip deploy]` in the pull request title, or the label `skip-deploy` | `[skip deploy]` in the pushed commit's message |
| Azure | `[skip deploy]` in the pull request's source commit message (Azure exposes no labels to a pipeline) | `[skip deploy]` in the built commit's message |

The default-branch run reads the merged commit's message, not the label. GitLab's default merge and squash commit messages and GitHub's merge commit message carry the request's title, and an Azure Repos merge is `Merged PR <n>: <title>`, so putting `[skip deploy]` in the title skips both runs; with a fast-forward or rebase merge, put it in the last commit's message. A label or title change on GitHub takes effect on the next push to the pull request, not on a re-run, which replays the original event.

Use it only for a change that leaves what each rule deploys unchanged. The next push to the default branch deploys only its own changes, so a skipped rule change reaches the tenants only when that rule changes again, or with `opentide deploy --strategy RELEASE --all` run by hand. Promotion is skipped too: rules merged in a `PREVIEW` status keep it. On GitLab the skipped jobs are left out of the pipeline (`rules: ... when: never`), and every `needs` on them is optional, so the pipeline still starts; on GitHub they show as skipped. On Azure the jobs start and their first step stops them, with exit 0 and a line saying why: Azure fills `Build.SourceVersionMessage` only inside a running step, so a job or stage `condition:` cannot read the commit message.

## Behind a proxy or a private CA

The generated file sets no proxy and no certificate: both belong to the runner's network. Set them as GitLab CI/CD variables (project or group) or Azure pipeline variables, which every job receives as environment variables, or in the runner's own environment (a self-hosted GitHub runner reads its `.env` file). Nothing in the generated file needs editing.

| Variable | Read by |
|----------|---------|
| `HTTP_PROXY`, `HTTPS_PROXY` | `pip` and opentide (either spelling) |
| `http_proxy`, `https_proxy` | `apt-get`, which installs `git` in the GitLab jobs, and `git` itself (lowercase only for plain HTTP) |
| `NO_PROXY`, `no_proxy` | Every tool above: hosts reached directly |
| `OPENTIDE_PROXY` | opentide only, the same as `opentide --proxy`: platform and lookup calls, not `pip` or `git` |

Set both spellings to the same values. A proxy defined only in capitals leaves `apt-get` without one, and the GitLab jobs that install `git` fail before opentide runs.

**A cloud tenant through the proxy and an internal one without it.** List the internal tenant's host in `NO_PROXY` and `no_proxy`, for example `NO_PROXY=splunk.internal.example,.internal.example`. opentide's platform clients honour it, so one deploy job reaches Sentinel through the proxy and Splunk directly. Sent through the proxy, a request for an internal tenant gets the proxy's HTML error page back where the Splunk client expects XML. There is no need to split the deploy per platform, and the generated file does not: the production job is the only one that commits deployment state, once per run ([production write-back](./ci-cd-deploys.md#production-write-back)).

To send only opentide's platform calls through the proxy while `pip` and `git` go direct, set `OPENTIDE_PROXY` instead of the four proxy variables. `NO_PROXY` still applies to it.

**A private certificate authority.** Point each tool at the CA bundle rather than turning verification off. In GitLab, a variable of type *File* holds the bundle and is exported as the path to it:

| Variable | Read by |
|----------|---------|
| `GIT_SSL_CAINFO` | `git` fetch and push in the generated jobs |
| `PIP_CERT` | `pip install` |
| `REQUESTS_CA_BUNDLE`, `SSL_CERT_FILE` | opentide's platform clients and lookups |

On GitLab, `CI_SERVER_TLS_CA_FILE` holds the CA the runner trusts for the GitLab server when the runner sets `tls-ca-file`, so `GIT_SSL_CAINFO: $CI_SERVER_TLS_CA_FILE` reuses it. `GIT_SSL_NO_VERIFY` also gets `git` past a private CA, but it turns certificate checks off for the fetch and for the push that carries the job token, so anyone between the runner and GitLab can read that token. The generated file never sets it.

## A slow tenant: the query check timeout

Each query the live check sends to a tenant may take 120 seconds. A query with no answer by then fails its own check with `query_check_timeout`, and the generated query validation fails with it: the step **Validate splunk queries on reviewed tenants** on GitHub, the job `validate_query_splunk` on GitLab, **Validate query (splunk)** on Azure (each named for its platform). When the tenant is up and only slow, raise the timeout instead of editing the job: set `OPENTIDE_QUERY_CHECK_TIMEOUT` to a number of seconds, the same as `opentide validate query --live --check-timeout` ([Slow queries and timeouts](../../cli/validate-query.md#slow-queries-and-timeouts)). It applies to the query validation only; the other validate steps, lint and the deploy jobs do not read it. A blank value counts as unset, and anything else that is not a positive number fails the job with exit `2` before a query is sent. Keep the job's own time limit above it: a run that checks many rules may wait this long on each.

| CI | Where to set it |
|----|-----------------|
| GitLab | A CI/CD variable of the project or group (**Settings → CI/CD → Variables**), which every job receives as an environment variable. Leave **Protect variable** off: merge request pipelines run on unprotected branches, and a protected variable is not exported to them |
| Azure | A pipeline variable (not a secret one), or one in a [variable group](./ci-cd.md#library-variable-groups); each script step receives it as an environment variable |
| GitHub | The workflow's `env:`. A job sees only what the workflow names, so a repository variable alone changes nothing: read it there, as the file reads `OPENTIDE_REPO_ROOT` |

On GitHub, add one line to the `env:` block at the top of the generated workflow, and set the repository variable (**Settings → Secrets and variables → Actions → Variables**) to the seconds. While the variable is unset the line is blank, which opentide reads as the default:

```yaml
env:
  OPENTIDE_REPO_ROOT: ${{ github.workspace }}
  OPENTIDE_QUERY_CHECK_TIMEOUT: ${{ vars.OPENTIDE_QUERY_CHECK_TIMEOUT }}
```

`opentide setup ci` writes no timeout, on any CI, and replaces the workflow whole when you run it again ([setup ci](../../cli/setup.md#setup-ci)): the line is a hand edit, so add it again after a regenerate. A variable on GitLab or Azure survives it, being no part of the file.

## Annotations, summaries and reports

In a GitHub Actions, GitLab CI or Azure Pipelines job (`GITHUB_ACTIONS`, `GITLAB_CI` or `TF_BUILD` is set), opentide adds to its usual output. Nothing has to be configured; `--json` turns all of it off, because stdout then holds the JSON document.

| Provider | Each finding of `validate` and `lint` | Job summary |
|----------|----------------------------------------|-------------|
| GitHub Actions | A workflow command on stdout, which GitHub shows on the line of the pull request's diff: `::error file=objects/rules/sentinel-kql-rule.yaml,line=8,endLine=8,col=8,endColumn=13,title=vocab_unknown::Value "clearr" is not a valid "tlp::1.0" vocabulary entry%0Ahelp: did you mean "clear"?` | Markdown appended to `$GITHUB_STEP_SUMMARY` |
| GitLab CI | None inline: GitLab shows the Code Quality report in the merge request widget on every tier, and on the lines of the diff on GitLab Ultimate | Markdown appended to `opentide-reports/summary.md` in the checkout, kept as an artifact |
| Azure Pipelines | `##vso[task.logissue type=error;sourcepath=…;linenumber=8;columnnumber=8;code=vocab_unknown;]…` (notes have no Azure level and are not sent) | A Markdown file attached with `##vso[task.uploadsummary]` |

On GitHub, which shows 10 annotations of each level per step, opentide writes the errors first, then the warnings, then the notices, 10 of each, and one notice counting the rest; the job summary and code scanning have them all.

The summary of `validate` and `lint` is the outcome line and a table of findings (severity, code linked to its [explanation](../../cli/diagnostics.md), location, message), at most 100 rows. `deploy` adds its plan: the strategies, and the rules per platform and tenant. A dry run (the pull-request job's) lists each rule as `Name (uuid)`; a real deploy lists the UUIDs alone, and a failed rule's name is in the failures table. `validate query` adds the queries sent per tenant. A `deploy` that found no rule to deploy adds a run warning on GitHub and Azure. Paths are relative to the checkout (`GITHUB_WORKSPACE`, `CI_PROJECT_DIR`, `BUILD_SOURCESDIRECTORY`), so they stay right when the workspace is a folder of the repository.

`validate` and `lint` also write their findings as a report file for the provider's code-quality view:

```bash
opentide validate --strict --format sarif --output opentide-reports/validate.sarif
opentide lint --strict --format codequality --output opentide-reports/lint.codequality.json
```

`--format sarif` is SARIF 2.1.0 for GitHub code scanning; each code is a rule whose help is its `opentide explain` page, and a vocabulary typo carries its fix. `--format codequality` is the Code Climate JSON GitLab reads from `artifacts:reports:codequality`. The report is written whatever the outcome, an empty one included, so a fixed finding closes its alert. Findings that name no file (two objects with the same id, for example) are left out of both formats, which need one; the log and the summary still show them. Without `--output` the report is the whole of stdout, with no code frames or annotations. With `--json`, `--output` is required.

`opentide setup ci` writes these into the validate job:

| Provider | Validate job |
|----------|--------------|
| GitHub Actions | `--format sarif` reports, uploaded as the `opentide-reports` artifact, and on a public repository sent to code scanning by a `code_scanning` job that needs `validate`, downloads the artifact and runs `github/codeql-action/upload-sarif@v4`. That job holds only `security-events: write`, so the token that writes alerts never sits next to the platform secrets. The alerts are in the categories `opentide/validate/` and `opentide/lint/` (each SARIF run's `automationDetails.id`); a failed upload never fails the run. Code scanning on a private repository needs GitHub Advanced Security: once it is on, remove `!github.event.repository.private` from the job's `if` |
| GitLab CI | `--format codequality` reports, one per command, merged by `after_script` into `opentide-reports/codequality.json`, the one file `artifacts:reports:codequality` declares; `opentide-reports/` is exposed in the merge request as "opentide reports". The query, staging and production jobs keep `opentide-reports/summary.md` |
| Azure Pipelines | `--format sarif` reports published as the `CodeAnalysisLogs` artifact, which the SARIF SAST Scans Tab extension reads |

Regenerate an existing pipeline with `opentide setup ci <github|gitlab|azure> --yes` to get them.

GitLab Runner uploads a Code Quality report as a single file and fails a job that declares more (`failed to copy content to form: only one file can be sent as raw`, seen on Runner 18.9). The generated validate job therefore writes `validate.codequality.json` and `lint.codequality.json`, and its `after_script` merges them into `opentide-reports/codequality.json` with a short Python script written into the pipeline, which runs on the job's `python` image:

```bash
python3 - opentide-reports/codequality.json \
  opentide-reports/validate.codequality.json opentide-reports/lint.codequality.json <<'PY'
# … reads each report, keeps each fingerprint once, writes the first path
PY
```

`after_script` runs after a failed command too, so the merge request shows the findings of the command that failed. A report that is missing (`lint` never ran because `validate` failed), empty, or cut short by a crash is skipped with a note in the log, so the merged file is always a valid report; an issue whose fingerprint is already in it is kept once. Through 0.20.1 the job declared both files, and on GitLab Runner 18.9 it failed after both commands had passed; regenerate it with `opentide setup ci gitlab --yes`.

## Documentation in CI

```bash
opentide generate docs --flavor github
```

The generated pipelines run `opentide generate docs --output docs` in a `document` job on the default branch and keep the pages as the `opentide-docs` artifact: `artifacts:paths` on GitLab, `actions/upload-artifact` on GitHub, `PublishBuildArtifacts` on Azure. Download it from the pipeline run, or add a job that publishes it (the pages are Markdown, so a static-site step must render them first). Through 0.20.1 the job rendered the pages and kept nothing, a few minutes of runner time per default-branch pipeline for no output.

The pages preview open pull and merge requests from the inflight shards on the default branch. A preview whose object fails its model check, or whose references stop resolving, is left out with a warning naming its shard, its pull or merge request and the error, and the committed object's page is written: one broken change never fails the job. The `inflight_shards` job checks each changed object the same way before it writes a shard, so an invalid object fails its own pull or merge request's pipeline, with the error, and never reaches the default branch. A job that fails or is cancelled leaves the previous run's pages as they were: `generate` moves its files into place only when a phase succeeds.

The flavor adapts to where the docs are read: `--flavor` if given, else the CI platform running the job (`GITHUB_ACTIONS` → `github`, `GITLAB_CI` → `gitlab`, `TF_BUILD` → `azure_devops`), else the host of the repository's `origin` remote (GitHub, GitLab or Azure DevOps, self-hosted included when the host name says so), else `[flavor] default` in `documentation.toml`, plain CommonMark (`generic`) out of the box. Another CI (Jenkins, CircleCI) no longer selects GitLab. See [`generate docs`](../../cli/generate.md).
