#### `opentide-connectors`
- **`CarbonBlack::deploy_report` returns `Deployed`.** It holds the rule's `ReportChange`, the other reports the rule's IOC was taken out of (`elsewhere`) and those it could not be taken out of (`left`); `ReportChange::IocRemoved` and `ReportDeploy::report` are removed: a rule's report is titled with its `name` ([#3619](https://github.com/opentidehq/opentide/issues/3619)).
#### `opentide-compile`
- **`carbon_black::Report::report` is removed.** The report's title is `Report::name`, and the deploy body has no `report` member ([#3619](https://github.com/opentidehq/opentide/issues/3619)).
#### `opentide-schema`
- **`CarbonBlackConfig::report` is removed.** A block that sets it fails the model's unknown-key check, which `validate` reports as `carbon_black_report_removed` ([#3619](https://github.com/opentidehq/opentide/issues/3619)).
