#!/usr/bin/env bash
# Whether a break of the facade's API is declared, for ci.yml's `facade-semver` and
# `facade-reexports`: SEMVER_BREAKING=true in $GITHUB_ENV, and both check as for a major release.
#
# The label `semver-breaking` declares it. A pull request reads its own labels ($LABELS, a JSON
# list); a push reads those of the pull request that made the commit, so that the merge stays
# green; the merge queue reads none. A lookup that failed reads as no label.
set -euo pipefail

names='[]'
if [[ "${GITHUB_EVENT_NAME}" == pull_request ]]; then
  names="${LABELS}"
elif [[ "${GITHUB_EVENT_NAME}" == push ]]; then
  names="$(gh api "repos/${GITHUB_REPOSITORY}/commits/${GITHUB_SHA}/pulls" \
    --jq '[.[].labels[].name]' || echo '[]')"
fi
if jq -e 'index("semver-breaking")' <<<"${names}" >/dev/null; then
  echo "SEMVER_BREAKING=true" >>"${GITHUB_ENV}"
fi
