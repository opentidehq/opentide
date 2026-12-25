- **SPL: `index=a, sourcetype=b` and `x*=admin` no longer fail, and a query that ends in a backslash
  does.** Splunk skips a comma between two search terms and takes a wildcard in the field of a
  comparison. It refuses `path=C:\dir\` at the end of a query and `IN` without a field or a list
  (`user=IN`); `opentide validate` now says so before a deploy. Checked against Splunk 10.6.1.
  ([#5106](https://github.com/opentidehq/opentide/issues/5106))
