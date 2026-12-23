- **HarfangLab's Sigma catalogue is what a 6.3.25 tenant accepts** ([#4197](https://github.com/opentidehq/opentide/issues/4197), [#4198](https://github.com/opentidehq/opentide/issues/4198), [#4199](https://github.com/opentidehq/opentide/issues/4199), [#4200](https://github.com/opentidehq/opentide/issues/4200)). The catalogue was rebuilt from a tenant's dry-run compiles of 898 candidate names, and the `harfanglab` dialect now checks and completes against it: 93 (product, category) pairs and 11,127 field entries, each with a description written here. The changes:
  - The 11 ETW Threat Intelligence categories are added (`etwti_ntreadvirtualmemory` and others).
  - Every category now has fields, so none goes unchecked any more. This includes the 7 categories 6.3 added (`wmi_event`, `ldap_request` and others).
  - Categories the documentation leaves out are added and marked undocumented, when the tenant's API or HarfangLab's stock rules name them: the `filesystem_*` categories, `ps_script`, and `auth_event` on Linux, among others.
  - The process, session and agent fields are listed per operating system instead of matched by prefix. A name that only looks like one (`ProcessMadeUp`, `SessionId`) is now reported. Eight Windows categories take no process fields.
  - The tenant refuses seven `eventlog` fields (`Computer`, `Keywords`, `Level`, `Message`, `Opcode`, `Provider`, `Task`), and they are now reported.

  An unknown field or category is still a warning. A rule that used one of these names, or a made-up `Process*` name, now gets the warning `sigma_unknown_field`.
