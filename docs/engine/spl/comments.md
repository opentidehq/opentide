---
title: "SPL comments"
description: "Splunk search comments are literal text ignored by the search processor."
---

# SPL comments

Splunk search comments are literal text ignored by the search processor. They appear in hand-written detections and in macros.

Citation: [Add comments to searches](https://docs.splunk.com/Documentation/Splunk/latest/Search/Addcommentstosearches)

## Authored form

Comments use **three backticks** on each side:

```spl
index=web ```only 4xx/5xx``` status>=400
| stats ```volume by dest``` count by dest
```

The processor replaces each comment with a **space**, so:

```spl
| stats```x```count by dest
```

becomes `| stats count by dest` (not `| statscount`).

## Macros vs comments

| Form | Meaning |
| --- | --- |
| `` `macro` `` / `` `macro(a,b)` `` | **Macro** expansion |
| `` ```comment``` `` | **Comment** |

Never treat a single-backtick pair as a comment.

## Limitations (Splunk behavior)

1. Do **not** place a comment immediately **before** a generating command (`tstats`, `makeresults`, `multisearch`, `gentimes`, `inputlookup`, …) — the search fails or misparses.
2. Text inside quoted strings is **not** a comment.
3. Backslash does **not** escape comment delimiters.
4. Prefer short comments; they are for humans, not control flow.

## Safe placement in detections

```spl
index=wineventlog EventCode=4688 ```process create```
| eval process_name=lower(process_name)
| stats ```unique dest/user pairs``` count by dest, user, process_name
```

```spl
| tstats count from datamodel=Endpoint.Processes
    where Processes.process_name=cmd.exe
    by Processes.dest
| `drop_dm_object_name(Processes)` ```CIM prefix strip```
```

## opentide engine notes

- Authored comments must remain in the source buffer (no stripping before highlight/analyze unless a future pipeline documents it).
- The grammar's `comment` token opens with a run of three or more backticks, may span lines, and ends at the next run of three or more, which it takes whole (a closing run of four backticks is all comment, so a macro glued to it loses its opening backtick). A run of three or more that never closes is not a comment: its backticks are stray characters (the last of a run can still open a macro) and the text after them is read as any other (#2840). A single-backtick pair is a macro only when it holds a name, then optionally `(arguments)`: `` `a b` `` is no macro, and its backticks are stray characters too. The lints' text scans (`scan.rs`) read comments and macros by the lexer's rule, and `lexer::tests::skip_hidden_reads_a_backtick_as_the_lexer_does` holds them to it.

## Related

- [macros.md](macros.md)
- [search-syntax.md](search-syntax.md)
