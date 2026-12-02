# datadog_message_template

A Datadog signal `message` holds a tag that is a conditional or a helper by its form, which Datadog's notification pages do not list.

Severity: warning. Reported by `opentide validate` and `opentide lint` (its `queries` check) on a `datadog` block (`platform::datadog::1.0`). Datadog's notification pages (a security rule's and a monitor's share one template language) list the conditionals `is_match`, `is_exact_match`, `if`, `is_alert`, `is_warning`, `is_recovery`, `is_warning_recovery`, `is_alert_recovery`, `is_alert_to_warning`, `is_no_data`, `is_no_data_recovery`, `is_priority`, `is_unknown`, `is_renotify` and `else`, and the helpers `eval`, `local_time`, `urlencode` and `raw`. `#` opens a conditional, `^` negates it and `/` closes it. A tag that starts with `#`, `^` or `/` followed by another word, or a word followed by quoted arguments, is read as one of them, so `{{#is_mtach "x" "y"}}` or `{{evl "1+1"}}` is a typo that Datadog may render as written. A backslash-escaped `\{{...}}` and the text of a raw block are not tags and are not read. A variable is never reported: `{{env}}` and `{{service.name}}` are tag variables whatever they are called. It is an advisory: the rule validates and deploys.

## Example

```yaml
configurations:
  datadog:
    message: |
      {{#is_mtach "@evt.name" "login"}}A login{{/is_mtach}}
```

## How to fix

Spell the conditional or helper as the page does, or, if the text is meant to show braces, wrap it in a raw block (`{{{{raw}}}}` ... `{{{{/raw}}}}`).
