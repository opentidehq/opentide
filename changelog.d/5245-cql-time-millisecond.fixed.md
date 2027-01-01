- **CrowdStrike `time:millisecond()` is computed where the event has a field `@timezone`.** A millisecond is the
  same in every zone, so the call no longer carries a box for those events.
  ([#5245](https://github.com/opentidehq/opentide/issues/5245))
