1. If a Sysdig block names `source: aws_cloudtrail`, run `opentide validate --fix`: it rewrites the source to `awscloudtrail`, the name Sysdig runs.
2. If a `lint.toml` table, a suppression or a SARIF baseline names `sysdig_source`, rename it to `sysdig_source_unknown`.
