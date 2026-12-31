- **CQL: a `%s` of `format()` that CrowdStrike's page gives no meaning is left to the vendor.**
  `%,s` and `%,.4s` (the flag `,` groups the digits of a number), and `%hs`, `%ls` and `%lx`
  (the page lists the length `h` for whole numbers, and no `l`), were written as if the flag
  or the length were absent. Such a call is now a box. A field that no `%` of a `%s` format
  reads no longer makes the call one. ([#5245](https://github.com/opentidehq/opentide/issues/5245))
