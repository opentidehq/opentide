- **CrowdStrike saved searches can hold only `defineTable()` stages.** `opentide explain query` left such a call as a box.
  Its tables are now read by the stages behind it, as CrowdStrike recommends for a table that several queries share.
  ([#5245](https://github.com/opentidehq/opentide/issues/5245))
