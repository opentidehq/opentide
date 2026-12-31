#### `opentide-lower`
- **ES|QL: `SORT` by a list whose order only the engine knows** ([#5242](https://github.com/opentidehq/opentide/issues/5242)). Of a list Elasticsearch 9.5.6 takes the least value for `SORT ip` and the greatest for `SORT ip DESC`. The box `order of the field's type` asked the same of both, so no answer was right for both. It is now also told `ASC` or `DESC`.
