# spl_type_mismatch

An eval or where expression with a value of the wrong type, which Splunk refuses.

Reported by the analysis engine in an SPL query (`splunk`), at the value or the operator. It is an error, a query the platform would reject: `opentide validate` (its `queries` check) and `opentide validate query` fail on it, and an editor running `opentide lsp start` shows it. Splunk checks these types before a search runs and answers `Type checking failed` or `The arguments to the 'len' function are invalid`.

A field can hold a number or a text, so a field alone is never reported where either fits. What a function or an operator returns has one type: `strftime` and `substr` return a text, `round` and `len` a number, `isnull` and `match` a condition (true or false).

A name with a point is a text too: outside single quotes `.` joins two values, so `foo.bar > 5` joins the fields `foo` and `bar` and compares a text with a number.

Nothing is reported about a macro, a `$token$` or a subsearch, nor about what is made of one.

### Example

```spl
index=main | eval hour=strftime(_time, "%H") | where strftime(_time, "%H") > 18
```

### How to fix

Make both sides one type: `tonumber(strftime(_time, "%H")) > 18`, or `substr(code, 1, 2)="10"` with the number in quotes. Write a field whose name has a point in single quotes (`'foo.bar' > 5`). Give `where` a comparison (`where isnotnull(user)`, not `where user`), and give `eval` a value: `eval ok=if(a=1, 1, 0)`, not `eval ok=(a=1)`.
