- **ES|QL: `CIDR_MATCH` with a network that the query computes is no longer answered wrongly.** With
  `EVAL w = "10.0.0.0/8" | WHERE CIDR_MATCH(source.ip, w)`, an address written `::ffff:10.1.2.3`, and
  for `::/0` every IPv4 address, was not found. Such a call is now left to Elasticsearch, and
  `opentide` says so. A network that is written in the call is checked as before.
  ([#5961](https://github.com/opentidehq/opentide/issues/5961))
