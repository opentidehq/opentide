- **CQL: a field such as `a[01]` or `a[x]` is no element of the array `a`.** After `splitString(as=a)`, such a
  field was read as empty. It now has its own value.
  ([#5245](https://github.com/opentidehq/opentide/issues/5245))
