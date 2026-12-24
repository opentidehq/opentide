- **A refused credential is no longer reported as a refused query.** `validate query --live` now
  reports `authentication_failed` for a `403` from SentinelOne and Carbon Black Cloud and for a
  `401` or `403` from an Elastic query, instead of a rejected query or an unreadable answer.
  `opentide query` names the credential too, also for CrowdStrike's `403` and HarfangLab's `401`
  and `403` (#4777).
