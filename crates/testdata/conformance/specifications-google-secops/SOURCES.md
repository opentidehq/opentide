# Google SecOps fixtures of the opentide specifications

Copied unchanged from [opentidehq/specifications](https://github.com/opentidehq/specifications) at `8bef017cdd18b3dc935a4ea8d35c05998c42cda8`, licensed under the EUPL-1.2 (CC BY 4.0 at that commit). Each invalid file's header comment names the code it expects; `crates/opentide-analysis/tests/google_secops.rs` asserts it, and `crates/opentide-yaral/tests/codes.rs` parses the assembled rules.

| File | From | Expected |
|------|------|----------|
| `google-secops.yaml` | `fixtures/platforms/` | no error |
| `rule-google-secops-process-1.0.yaml` | `fixtures/valid/` | no error |
| `rule-google-secops-spray-1.0.yaml` | `fixtures/valid/` | no error (its hunt too) |
| `rule-google-secops-process-1.0.yaral` | `fixtures/platforms/google-secops/` | the rule deploy assembles; no error |
| `rule-google-secops-spray-1.0.yaral` | `fixtures/platforms/google-secops/` | the rule deploy assembles; no error |
| `rule-google-secops-section-header.yaml` | `fixtures/invalid/` | `yaral_section_header` |
| `rule-google-secops-condition-comment.yaml` | `fixtures/invalid/` | `yaral_section_empty` |
| `rule-google-secops-sliding-no-pivot.yaml` | `fixtures/invalid/` | `yaral_match_shape` |
| `rule-google-secops-missing-condition.yaml` | `fixtures/invalid/` | `yaral_section_missing` |
| `rule-google-secops-hourly.yaml` | `fixtures/invalid/` | `google_secops_run_frequency`, `google_secops_schedule` |
| `rule-google-secops-meta-reserved.yaml` | `fixtures/invalid/` | `google_secops_meta_key` |
