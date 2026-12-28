- **`opentide.analysis` places a finding correctly in a query whose lines end with a lone carriage return**
  ([#5325](https://github.com/opentidehq/opentide/issues/5325)): `check_query` gave a span over
  several such lines an end on the line after its last character.
