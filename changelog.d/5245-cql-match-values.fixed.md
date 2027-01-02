- **CrowdStrike `match()` and `!matchAsArray()` outside what their pages allow are left to the vendor.**
  A `mode` that is not `string`, `cidr` or `glob` as written (`mode=CIDR`) was read in small
  letters, and `!matchAsArray()` without `nrows`, with an `nrows` above 10 or with a `mode` was
  lowered as the `!match()` of the same words. Each is now a box.
