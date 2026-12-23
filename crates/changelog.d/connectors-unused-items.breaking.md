#### `opentide-connectors`
- **Public items nothing used are gone.** opentide never called them, and the facade (`opentide`) never exported them.
  - `runtime::fan_out`, `runtime::cancel_when`, `runtime::TenantRun` and `runtime::Rows`: run each tenant's work on `runtime::block_on`, and cancel its `CancellationToken` yourself
  - the `progress` module (`TenantEvent`, `ProgressSink`, `Ndjson`, `Silent`): the command line writes its own `tenant` events, and their format is unchanged
  - `Request::set_read_only`: build the request with `RequestBuilder::read_only`
  - `RetryPolicy::is_transient`: call `retry::is_transient_status`
  - `error::from_reqwest`, `elastic::DEFAULT_CLIENT_TIMEOUT`, `graylog::DEFINITION_CREATED` and `drift::policy::CONTRACT`: no replacement
#### `opentide-compile`
- **`bitdefender::TARGET_UNKNOWN` and `graylog::ALIAS_UNKNOWN` are gone.** Use `CompileCode::BitdefenderTargetUnknown.as_str()` and `CompileCode::GraylogAliasUnknown.as_str()`, which they held.
