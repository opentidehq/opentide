#### `opentide-connectors`
- **Public items nothing used are gone** ([#4642](https://github.com/opentidehq/opentide/pull/4642)). opentide never called them, and the facade (`opentide`) never exported them.
  - `runtime::fan_out`, `runtime::cancel_when`, `runtime::TenantRun` and `runtime::Rows`: run each tenant's work on `runtime::block_on`, and cancel its `CancellationToken` yourself
  - the `progress` module (`TenantEvent`, `ProgressSink`, `Ndjson`, `Silent`): the command line writes its own `tenant` events, and their format is unchanged
  - `error::from_reqwest`, `elastic::DEFAULT_CLIENT_TIMEOUT`, `graylog::DEFINITION_CREATED` and `drift::policy::CONTRACT`: no replacement
#### `opentide-compile`
- **`bitdefender::TARGET_UNKNOWN` and `graylog::ALIAS_UNKNOWN` are gone** ([#4642](https://github.com/opentidehq/opentide/pull/4642)). Use `CompileCode::BitdefenderTargetUnknown.as_str()` and `CompileCode::GraylogAliasUnknown.as_str()`, which they held.
