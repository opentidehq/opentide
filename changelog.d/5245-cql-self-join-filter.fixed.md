- **CrowdStrike `!selfJoinFilter()` after another negated join keeps every event it should.** The
  second call read the marks that the first had left on the events, and dropped some that had no
  matching event of their own. ([#6206](https://github.com/opentidehq/opentide/issues/6206))
