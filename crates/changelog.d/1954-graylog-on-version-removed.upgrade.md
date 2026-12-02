#### `opentide-connectors`
- Build the Graylog deployer as `Graylog`, not `Graylog::on_version(version)`. To deploy for a known version, attach it to the request with `DeployRequest::with_state(TenantState::of(version))`, or let `Deployer::begin` read it from the tenant.
