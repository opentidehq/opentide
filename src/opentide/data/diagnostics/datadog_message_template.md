# datadog_message_template

A Datadog signal `message` holds a tag that is a conditional or a helper by its form, which Datadog's notification variables page does not list.

Severity: warning. Reported by `opentide validate` and `opentide lint` (its `queries` check) on a `datadog` block (`platform::datadog::1.0`). The page lists five conditionals (`#is_match`, `^is_match`, `#is_exact_match`, `^is_exact_match`, `#if`) and three helpers besides `raw` (`eval`, `local_time`, `urlencode`). A tag that starts with `#`, `^` or `/` followed by another word, or a word followed by quoted arguments, is read as one of them, so `{{#is_mtach "x" "y"}}` or `{{evl "1+1"}}` is a typo that Datadog renders as written. A variable is never reported: `{{env}}` and `{{service.name}}` are tag variables whatever they are called. It is an advisory: the rule validates and deploys.

## Example

```yaml
configurations:
  datadog:
    message: |
      {{#is_mtach "@evt.name" "login"}}A login{{/is_mtach}}
```

## How to fix

Spell the conditional or helper as the page does, or, if the text is meant to show braces, wrap it in a raw block (`{{{{raw}}}}` ... `{{{{/raw}}}}`).
