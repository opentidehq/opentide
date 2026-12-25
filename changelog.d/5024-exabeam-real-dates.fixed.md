- **Exabeam: a range bound that is no real date is an error.** `opentide validate` reports
  `exabeam_range` for `time:[2026-02-30T00:00:00Z TO *]`, an hour 25 or a zone of `+99:00`. It read them
  as a later moment, or let them pass. ([#5024](https://github.com/opentidehq/opentide/issues/5024))
