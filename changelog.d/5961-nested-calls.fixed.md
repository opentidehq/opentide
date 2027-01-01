- **ES|QL: a query with calls inside calls no longer takes minutes to read.** The arguments of
  `BUCKET`, `DATE_TRUNC`, `MV_SLICE`, `MV_SORT`, `REPLACE`, `SUBSTRING` and similar functions were
  read up to three times each, so every further level of such calls took two or three times as long.
  Each argument is now read once.
  ([#5961](https://github.com/opentidehq/opentide/issues/5961))
