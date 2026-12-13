# microsoft_defender_placeholder_limit

A Microsoft Defender alert title or description references more than the three columns Graph accepts.

Severity: error. Reported by `opentide validate` (its `schema` check) and `opentide lint` (its `queries` check) on a `microsoft_defender` block (microsoft-defender-1.0), at `alert.title` or `alert.description`, when the field references more than three distinct columns as `{{Column}}`. Only an identifier between the braces, with no space, counts (`{{AccountName}}`, the form the docs show): JSON or prose in braces, and `{{ AccountName }}`, whose substitution is not documented, do not. Microsoft's [custom detection docs](https://learn.microsoft.com/en-us/defender-xdr/custom-detection-rules) (read 2026-11-26) say of a dynamic alert title and description: "You can reference up to three columns in each field." A column referenced twice counts once. Graph creates a rule with a fourth (`201`) and refuses it when the rule is enabled (`400`, "Dynamic properties in alertTitle and alertDescription must not exceed 3 fields.", observed on 2026-12-11), so a deploy that enables the rule fails. It was a warning until opentide 1.3.0 (microsoft-defender-1.0 1.6, #3500); `opentide validate` now fails on it.

## Example

```yaml
configurations:
  microsoft_defender:
    alert:
      title: "{{AccountName}} ran {{FileName}} on {{DeviceName}} from {{FolderPath}}"
```

## How to fix

Keep three columns in the field, and show the others as custom details (`alert.custom_details`), which the alert side panel lists.
