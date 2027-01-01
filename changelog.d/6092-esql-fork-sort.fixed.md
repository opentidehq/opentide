- **ES|QL: a `SORT` in a branch of `FORK`, or before it, orders the rows behind it.** In
  `FORK (SORT n DESC) (WHERE n == 1) | WHERE _fork == "fork1" | LIMIT 2` the `LIMIT` took any two
  rows of the branch. It takes the two with the largest `n` now, as Elasticsearch does, and the same
  holds for a `SORT` before the `FORK` and for one at the end of a subquery of `FROM`. Which branch
  or subquery gives its rows first changes from run to run in Elasticsearch, and `opentide` says so.
  Behind a `LOOKUP JOIN` no order is kept, since Elastic says that a join may not keep one.
  ([#6092](https://github.com/opentidehq/opentide/issues/6092),
  [#6126](https://github.com/opentidehq/opentide/issues/6126),
  [#6131](https://github.com/opentidehq/opentide/issues/6131))
