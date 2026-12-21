#### `opentide-sigma`
- **The HarfangLab dialect reads a `re` value with `regex-syntax`, not RE2** ([#4202](https://github.com/opentidehq/opentide/issues/4202), [#4203](https://github.com/opentidehq/opentide/issues/4203)). `sigma_invalid_regex` under `Dialect::HarfangLab` reports what the `regex` crate's parser refuses (`\Q…\E`, `\101`) and takes what it takes (`(?x)`, `(?i-u)`, `\u2800`, `a{1,1001}`); the standard dialect still reads RE2.
  - `sigma_invalid_regex`: the inline-flag warning is the standard dialect's alone
  - `sigma_modifier_unsupported`: under HarfangLab, the warning on `i`, `m` and `s` names the inline flag group (`(?i)`) to write instead
