#### `opentide-connectors`
- **`Graylog::on_version` is removed; `Graylog` is a unit struct** ([opentide#1954](https://github.com/opentidehq/opentide/issues/1954)). A deploy reads the tenant's version once, in `Deployer::begin`, and passes it to each rule as the request's `TenantState`, so a `Graylog` value no longer holds a version.
