# External detection corpus

Full analytic rules are kept as authored. The v1 grammars accept a prefix of each rule (KQL `where` pipes before `summarize` assignments; SPL after a leading macro when the search is a field comparison). `external_corpus.rs` injects `frobnicate` or `notacommand` on that prefix and requires the unknown-operator or unknown-command diagnostic. The broken full file must also produce at least one diagnostic.

Queries are extracted from public detection content for conformance.
Each broken file is the same query with one injected fault.

## KQL — Azure/Azure-Sentinel (MIT)

Licence text: [`LICENSE.MIT-Azure-Sentinel.txt`](LICENSE.MIT-Azure-Sentinel.txt). The queries are extracted from the rules' YAML; the `.broken.` files are modified copies (one injected fault each).

- `ADFSDBNamedPipeConnection` from `Solutions` analytic rule `ADFSDBNamedPipeConnection.yaml`
- `ADFSDomainTrustMods` from `Solutions` analytic rule `ADFSDomainTrustMods.yaml`
- `ADFSRemoteAuthSyncConnection` from `Solutions` analytic rule `ADFSRemoteAuthSyncConnection.yaml`
- `ADFSRemoteHTTPNetworkConnection` from `Solutions` analytic rule `ADFSRemoteHTTPNetworkConnection.yaml`
- `ADFSSignInLogsPasswordSpray` from `Solutions` analytic rule `ADFSSignInLogsPasswordSpray.yaml`
- `AccountCreatedDeletedByNonApprovedUser` from `Solutions` analytic rule `AccountCreatedDeletedByNonApprovedUser.yaml`
- `AccountCreatedandDeletedinShortTimeframe` from `Solutions` analytic rule `AccountCreatedandDeletedinShortTimeframe.yaml`
- `AdminPromoAfterRoleMgmtAppPermissionGrant` from `Solutions` analytic rule `AdminPromoAfterRoleMgmtAppPermissionGrant.yaml`
- `AnomalousUserAppSigninLocationIncrease-detection` from `Solutions` analytic rule `AnomalousUserAppSigninLocationIncrease-detection.yaml`
- `ExcessiveLogonFailures` from `Solutions` analytic rule `ExcessiveLogonFailures.yaml`
- `ExchangeOABVirtualDirectoryAttributeContainingPotentialWebshell` from `Solutions` analytic rule `ExchangeOABVirtualDirectoryAttributeContainingPotentialWebshell.yaml`
- `GainCodeExecutionADFSViaSMB` from `Solutions` analytic rule `GainCodeExecutionADFSViaSMB.yaml`
- `LocalDeviceJoinInfoAndTransportKeyRegKeysAccess` from `Solutions` analytic rule `LocalDeviceJoinInfoAndTransportKeyRegKeysAccess.yaml`
- `MultipleFailedFollowedBySuccess` from `Solutions` analytic rule `MultipleFailedFollowedBySuccess.yaml`
- `SigninBruteForce` from `Solutions` analytic rule `SigninBruteForce.yaml`

## SPL — splunk/security_content (Apache-2.0)

Licence text: [`LICENSE.Apache-2.0.txt`](LICENSE.Apache-2.0.txt). The repository ships no `NOTICE` file. The searches are extracted from the detections' YAML; the `.broken.` files are modified copies (one injected fault each), as Apache-2.0 §4(b) asks us to state.

- `7zip_commandline_to_smb_share_path` from `detections/endpoint/7zip_commandline_to_smb_share_path.yml`
- `access_lsass_memory_for_dump_creation` from `detections/endpoint/access_lsass_memory_for_dump_creation.yml`
- `active_directory_lateral_movement_identified` from `detections/endpoint/active_directory_lateral_movement_identified.yml`
- `active_directory_privilege_escalation_identified` from `detections/endpoint/active_directory_privilege_escalation_identified.yml`
- `active_setup_registry_autostart` from `detections/endpoint/active_setup_registry_autostart.yml`
- `add_defaultuser_and_password_in_registry` from `detections/endpoint/add_defaultuser_and_password_in_registry.yml`
- `add_or_set_windows_defender_exclusion` from `detections/endpoint/add_or_set_windows_defender_exclusion.yml`
- `adsisearcher_account_discovery` from `detections/endpoint/adsisearcher_account_discovery.yml`
- `advanced_ip_or_port_scanner_execution` from `detections/endpoint/advanced_ip_or_port_scanner_execution.yml`
- `allow_file_and_printing_sharing_in_firewall` from `detections/endpoint/allow_file_and_printing_sharing_in_firewall.yml`
- `allow_inbound_traffic_by_firewall_rule_registry` from `detections/endpoint/allow_inbound_traffic_by_firewall_rule_registry.yml`
- `allow_inbound_traffic_in_firewall_rule` from `detections/endpoint/allow_inbound_traffic_in_firewall_rule.yml`
- `allow_network_discovery_in_firewall` from `detections/endpoint/allow_network_discovery_in_firewall.yml`
- `allow_operation_with_consent_admin` from `detections/endpoint/allow_operation_with_consent_admin.yml`

## ES|QL, EQL, Lucene — SigmaHQ/sigma (Detection Rule License 1.1)

SigmaHQ rules at `SigmaHQ/sigma@05d1031f537e830b76da53bae2400c5814c89165`, converted with `pysigma-backend-elasticsearch` 2.1.1 (pySigma 1.5.1, no processing pipeline, so Sigma field names are kept) by its `ESQLBackend`, `EqlBackend`, and `LuceneBackend`. The converted queries are modified forms of the rules, shared under the Detection Rule License 1.1: [`LICENSE.DRL-1.1.md`](LICENSE.DRL-1.1.md). Each `.broken.` twin is the same query with one injected fault: ES|QL `| where` becomes `| frobnicate`, EQL `where` becomes `wehre`, and Lucene gains an unbalanced `(`. `sigma.tsv` is the machine-readable list.

Elastic's own prebuilt rules (`elastic/detection-rules`) are Elastic License 2.0 and are not vendored; `crates/opentide-analysis/tests/elastic_detection_rules.rs` reads them from a checkout.

### ES|QL
- `proc_creation_win_auditpol_nt_resource_kit_usage.esql` from [`rules/windows/process_creation/proc_creation_win_auditpol_nt_resource_kit_usage.yml`](https://github.com/SigmaHQ/sigma/blob/05d1031f537e830b76da53bae2400c5814c89165/rules/windows/process_creation/proc_creation_win_auditpol_nt_resource_kit_usage.yml) (c6c56ada-612b-42d1-9a29-adad3c5c2c1e), author: Nasreddine Bencherchali (Nextron Systems)
- `proc_creation_lnx_apt_shell_execution.esql` from [`rules/linux/process_creation/proc_creation_lnx_apt_shell_execution.yml`](https://github.com/SigmaHQ/sigma/blob/05d1031f537e830b76da53bae2400c5814c89165/rules/linux/process_creation/proc_creation_lnx_apt_shell_execution.yml) (bb382fd5-b454-47ea-a264-1828e4c766d6), author: Nasreddine Bencherchali (Nextron Systems)
- `proc_creation_macos_applescript.esql` from [`rules/macos/process_creation/proc_creation_macos_applescript.yml`](https://github.com/SigmaHQ/sigma/blob/05d1031f537e830b76da53bae2400c5814c89165/rules/macos/process_creation/proc_creation_macos_applescript.yml) (1bc2e6c5-0885-472b-bed6-be5ea8eace55), author: Alejandro Ortuno, oscd.community
- `net_connection_lnx_back_connect_shell_dev.esql` from [`rules/linux/network_connection/net_connection_lnx_back_connect_shell_dev.yml`](https://github.com/SigmaHQ/sigma/blob/05d1031f537e830b76da53bae2400c5814c89165/rules/linux/network_connection/net_connection_lnx_back_connect_shell_dev.yml) (83dcd9f6-9ca8-4af7-a16e-a1c7a6b51871), author: Florian Roth (Nextron Systems)
- `file_event_lnx_persistence_sudoers_files.esql` from [`rules/linux/file_event/file_event_lnx_persistence_sudoers_files.yml`](https://github.com/SigmaHQ/sigma/blob/05d1031f537e830b76da53bae2400c5814c89165/rules/linux/file_event/file_event_lnx_persistence_sudoers_files.yml) (ddb26b76-4447-4807-871f-1b035b2bfa5d), author: Nasreddine Bencherchali (Nextron Systems)
- `aws_cloudtrail_bucket_block_public_access_weakened.esql` from [`rules/cloud/aws/cloudtrail/aws_cloudtrail_bucket_block_public_access_weakened.yml`](https://github.com/SigmaHQ/sigma/blob/05d1031f537e830b76da53bae2400c5814c89165/rules/cloud/aws/cloudtrail/aws_cloudtrail_bucket_block_public_access_weakened.yml) (ab18a523-e093-4ac6-8303-8c47431f4fca), author: Shoban Chiddarth
- `azure_aadhybridhealth_adfs_new_server.esql` from [`rules/cloud/azure/activity_logs/azure_aadhybridhealth_adfs_new_server.yml`](https://github.com/SigmaHQ/sigma/blob/05d1031f537e830b76da53bae2400c5814c89165/rules/cloud/azure/activity_logs/azure_aadhybridhealth_adfs_new_server.yml) (288a39fc-4914-4831-9ada-270e9dc12cb4), author: Roberto Rodriguez (Cyb3rWard0g), OTR (Open Threat Research), MSTIC
- `dns_query_win_cloudflared_communication.esql` from [`rules/windows/dns_query/dns_query_win_cloudflared_communication.yml`](https://github.com/SigmaHQ/sigma/blob/05d1031f537e830b76da53bae2400c5814c89165/rules/windows/dns_query/dns_query_win_cloudflared_communication.yml) (a1d9eec5-33b2-4177-8d24-27fe754d0812), author: Nasreddine Bencherchali (Nextron Systems)
- `win_security_access_token_abuse.esql` from [`rules/windows/builtin/security/account_management/win_security_access_token_abuse.yml`](https://github.com/SigmaHQ/sigma/blob/05d1031f537e830b76da53bae2400c5814c89165/rules/windows/builtin/security/account_management/win_security_access_token_abuse.yml) (02f7c9c1-1ae8-4c6a-8add-04693807f92f), author: Michaela Adams, Zach Mathis
- `posh_ps_active_directory_module_dll_import.esql` from [`rules/windows/powershell/powershell_script/posh_ps_active_directory_module_dll_import.yml`](https://github.com/SigmaHQ/sigma/blob/05d1031f537e830b76da53bae2400c5814c89165/rules/windows/powershell/powershell_script/posh_ps_active_directory_module_dll_import.yml) (9e620995-f2d8-4630-8430-4afd89f77604), author: frack113, Nasreddine Bencherchali
- `lnx_auditd_audio_capture.esql` from [`rules/linux/auditd/lnx_auditd_audio_capture.yml`](https://github.com/SigmaHQ/sigma/blob/05d1031f537e830b76da53bae2400c5814c89165/rules/linux/auditd/lnx_auditd_audio_capture.yml) (a7af2487-9c2f-42e4-9bb9-ff961f0561d5), author: Pawel Mazur, Milad Cheraghi
- `okta_admin_activity_from_proxy_query.esql` from [`rules/identity/okta/okta_admin_activity_from_proxy_query.yml`](https://github.com/SigmaHQ/sigma/blob/05d1031f537e830b76da53bae2400c5814c89165/rules/identity/okta/okta_admin_activity_from_proxy_query.yml) (9058ca8b-f397-4fd1-a9fa-2b7aad4d6309), author: Muhammad Faisal @faisalusuf

### EQL
- `proc_creation_win_auditpol_nt_resource_kit_usage.eql` from [`rules/windows/process_creation/proc_creation_win_auditpol_nt_resource_kit_usage.yml`](https://github.com/SigmaHQ/sigma/blob/05d1031f537e830b76da53bae2400c5814c89165/rules/windows/process_creation/proc_creation_win_auditpol_nt_resource_kit_usage.yml) (c6c56ada-612b-42d1-9a29-adad3c5c2c1e), author: Nasreddine Bencherchali (Nextron Systems)
- `proc_creation_lnx_awk_shell_spawn.eql` from [`rules/linux/process_creation/proc_creation_lnx_awk_shell_spawn.yml`](https://github.com/SigmaHQ/sigma/blob/05d1031f537e830b76da53bae2400c5814c89165/rules/linux/process_creation/proc_creation_lnx_awk_shell_spawn.yml) (8c1a5675-cb85-452f-a298-b01b22a51856), author: Li Ling, Andy Parkidomo, Robert Rakowski, Blake Hartstein (Bloomberg L.P.)
- `proc_creation_macos_applescript.eql` from [`rules/macos/process_creation/proc_creation_macos_applescript.yml`](https://github.com/SigmaHQ/sigma/blob/05d1031f537e830b76da53bae2400c5814c89165/rules/macos/process_creation/proc_creation_macos_applescript.yml) (1bc2e6c5-0885-472b-bed6-be5ea8eace55), author: Alejandro Ortuno, oscd.community
- `net_connection_lnx_crypto_mining_indicators.eql` from [`rules/linux/network_connection/net_connection_lnx_crypto_mining_indicators.yml`](https://github.com/SigmaHQ/sigma/blob/05d1031f537e830b76da53bae2400c5814c89165/rules/linux/network_connection/net_connection_lnx_crypto_mining_indicators.yml) (a46c93b7-55ed-4d27-a41b-c259456c4746), author: Florian Roth (Nextron Systems)
- `file_event_lnx_persistence_sudoers_files.eql` from [`rules/linux/file_event/file_event_lnx_persistence_sudoers_files.yml`](https://github.com/SigmaHQ/sigma/blob/05d1031f537e830b76da53bae2400c5814c89165/rules/linux/file_event/file_event_lnx_persistence_sudoers_files.yml) (ddb26b76-4447-4807-871f-1b035b2bfa5d), author: Nasreddine Bencherchali (Nextron Systems)
- `aws_cloudtrail_bucket_block_public_access_weakened.eql` from [`rules/cloud/aws/cloudtrail/aws_cloudtrail_bucket_block_public_access_weakened.yml`](https://github.com/SigmaHQ/sigma/blob/05d1031f537e830b76da53bae2400c5814c89165/rules/cloud/aws/cloudtrail/aws_cloudtrail_bucket_block_public_access_weakened.yml) (ab18a523-e093-4ac6-8303-8c47431f4fca), author: Shoban Chiddarth
- `azure_aadhybridhealth_adfs_new_server.eql` from [`rules/cloud/azure/activity_logs/azure_aadhybridhealth_adfs_new_server.yml`](https://github.com/SigmaHQ/sigma/blob/05d1031f537e830b76da53bae2400c5814c89165/rules/cloud/azure/activity_logs/azure_aadhybridhealth_adfs_new_server.yml) (288a39fc-4914-4831-9ada-270e9dc12cb4), author: Roberto Rodriguez (Cyb3rWard0g), OTR (Open Threat Research), MSTIC
- `dns_query_win_cloudflared_communication.eql` from [`rules/windows/dns_query/dns_query_win_cloudflared_communication.yml`](https://github.com/SigmaHQ/sigma/blob/05d1031f537e830b76da53bae2400c5814c89165/rules/windows/dns_query/dns_query_win_cloudflared_communication.yml) (a1d9eec5-33b2-4177-8d24-27fe754d0812), author: Nasreddine Bencherchali (Nextron Systems)
- `win_security_access_token_abuse.eql` from [`rules/windows/builtin/security/account_management/win_security_access_token_abuse.yml`](https://github.com/SigmaHQ/sigma/blob/05d1031f537e830b76da53bae2400c5814c89165/rules/windows/builtin/security/account_management/win_security_access_token_abuse.yml) (02f7c9c1-1ae8-4c6a-8add-04693807f92f), author: Michaela Adams, Zach Mathis
- `posh_ps_aadinternals_cmdlets_execution.eql` from [`rules/windows/powershell/powershell_script/posh_ps_aadinternals_cmdlets_execution.yml`](https://github.com/SigmaHQ/sigma/blob/05d1031f537e830b76da53bae2400c5814c89165/rules/windows/powershell/powershell_script/posh_ps_aadinternals_cmdlets_execution.yml) (91e69562-2426-42ce-a647-711b8152ced6), author: Austin Songer (@austinsonger), Nasreddine Bencherchali (Nextron Systems), Swachchhanda Shrawan Poudel (Nextron Systems)
- `lnx_auditd_audio_capture.eql` from [`rules/linux/auditd/lnx_auditd_audio_capture.yml`](https://github.com/SigmaHQ/sigma/blob/05d1031f537e830b76da53bae2400c5814c89165/rules/linux/auditd/lnx_auditd_audio_capture.yml) (a7af2487-9c2f-42e4-9bb9-ff961f0561d5), author: Pawel Mazur, Milad Cheraghi
- `okta_fastpass_phishing_detection.eql` from [`rules/identity/okta/okta_fastpass_phishing_detection.yml`](https://github.com/SigmaHQ/sigma/blob/05d1031f537e830b76da53bae2400c5814c89165/rules/identity/okta/okta_fastpass_phishing_detection.yml) (ee39a9f7-5a79-4b0a-9815-d36b3cf28d3e), author: Austin Songer @austinsonger

### Lucene
- `proc_creation_win_powershell_base64_encoded_obfusc.lucene` from [`rules/windows/process_creation/proc_creation_win_powershell_base64_encoded_obfusc.yml`](https://github.com/SigmaHQ/sigma/blob/05d1031f537e830b76da53bae2400c5814c89165/rules/windows/process_creation/proc_creation_win_powershell_base64_encoded_obfusc.yml) (8d01b53f-456f-48ee-90f6-bc28e67d4e35), author: Florian Roth (Nextron Systems)
- `net_connection_lnx_ngrok_tunnel.lucene` from [`rules/linux/network_connection/net_connection_lnx_ngrok_tunnel.yml`](https://github.com/SigmaHQ/sigma/blob/05d1031f537e830b76da53bae2400c5814c89165/rules/linux/network_connection/net_connection_lnx_ngrok_tunnel.yml) (19bf6fdb-7721-4f3d-867f-53467f6a5db6), author: Florian Roth (Nextron Systems)
- `file_event_win_susp_dpapi_backup_and_cert_export_ioc.lucene` from [`rules/windows/file/file_event/file_event_win_susp_dpapi_backup_and_cert_export_ioc.yml`](https://github.com/SigmaHQ/sigma/blob/05d1031f537e830b76da53bae2400c5814c89165/rules/windows/file/file_event/file_event_win_susp_dpapi_backup_and_cert_export_ioc.yml) (7892ec59-c5bb-496d-8968-e5d210ca3ac4), author: Nounou Mbeiri, Nasreddine Bencherchali (Nextron Systems)
- `aws_cloudtrail_bucket_block_public_access_weakened.lucene` from [`rules/cloud/aws/cloudtrail/aws_cloudtrail_bucket_block_public_access_weakened.yml`](https://github.com/SigmaHQ/sigma/blob/05d1031f537e830b76da53bae2400c5814c89165/rules/cloud/aws/cloudtrail/aws_cloudtrail_bucket_block_public_access_weakened.yml) (ab18a523-e093-4ac6-8303-8c47431f4fca), author: Shoban Chiddarth
- `azure_ad_certificate_based_authencation_enabled.lucene` from [`rules/cloud/azure/audit_logs/azure_ad_certificate_based_authencation_enabled.yml`](https://github.com/SigmaHQ/sigma/blob/05d1031f537e830b76da53bae2400c5814c89165/rules/cloud/azure/audit_logs/azure_ad_certificate_based_authencation_enabled.yml) (c2496b41-16a9-4016-a776-b23f8910dc58), author: Harjot Shah Singh, '@cyb3rjy0t'
- `dns_query_win_common_malware_hosting_services.lucene` from [`rules/windows/dns_query/dns_query_win_common_malware_hosting_services.yml`](https://github.com/SigmaHQ/sigma/blob/05d1031f537e830b76da53bae2400c5814c89165/rules/windows/dns_query/dns_query_win_common_malware_hosting_services.yml) (f8c1e80b-c73a-476a-ae24-6c72528b1521), author: Ahmed Nosir (@egycondor)
- `win_security_access_token_abuse.lucene` from [`rules/windows/builtin/security/account_management/win_security_access_token_abuse.yml`](https://github.com/SigmaHQ/sigma/blob/05d1031f537e830b76da53bae2400c5814c89165/rules/windows/builtin/security/account_management/win_security_access_token_abuse.yml) (02f7c9c1-1ae8-4c6a-8add-04693807f92f), author: Michaela Adams, Zach Mathis
- `posh_ps_invoke_obfuscation_via_rundll.lucene` from [`rules/windows/powershell/powershell_script/posh_ps_invoke_obfuscation_via_rundll.yml`](https://github.com/SigmaHQ/sigma/blob/05d1031f537e830b76da53bae2400c5814c89165/rules/windows/powershell/powershell_script/posh_ps_invoke_obfuscation_via_rundll.yml) (e6cb92b4-b470-4eb8-8a9d-d63e8583aae0), author: Timur Zinniatullin, oscd.community
- `okta_fastpass_phishing_detection.lucene` from [`rules/identity/okta/okta_fastpass_phishing_detection.yml`](https://github.com/SigmaHQ/sigma/blob/05d1031f537e830b76da53bae2400c5814c89165/rules/identity/okta/okta_fastpass_phishing_detection.yml) (ee39a9f7-5a79-4b0a-9815-d36b3cf28d3e), author: Austin Songer @austinsonger
- `gcp_access_policy_deleted.lucene` from [`rules/cloud/gcp/audit/gcp_access_policy_deleted.yml`](https://github.com/SigmaHQ/sigma/blob/05d1031f537e830b76da53bae2400c5814c89165/rules/cloud/gcp/audit/gcp_access_policy_deleted.yml) (32438676-1dba-4ac7-bf69-b86cba995e05), author: Bryan Lim

### Lucene, Carbon Black Cloud

The same SigmaHQ commit, converted with `pysigma-backend-carbonblack` 0.1.14 (MIT; pySigma 1.5.1) and its `CarbonBlack_pipeline`, which maps Sigma fields to Carbon Black Cloud process search fields, by `scripts/engine/sigma_carbon_black_corpus.py`: the first eight rules (by path) that convert in each of `process_creation`, `image_load`, `file_event`, `network_connection` and `registry_set`. They are in `lucene-carbon-black/`, checked in the Carbon Black dialect (`crates/opentide-lucene/tests/external_carbon_black.rs`). Each `.broken.` twin gains an unbalanced `(`.

- `proc_creation_win_7zip_exfil_dmp_files.lucene` from [`rules/windows/process_creation/proc_creation_win_7zip_exfil_dmp_files.yml`](https://github.com/SigmaHQ/sigma/blob/05d1031f537e830b76da53bae2400c5814c89165/rules/windows/process_creation/proc_creation_win_7zip_exfil_dmp_files.yml) (ec570e53-4c76-45a9-804d-dc3f355ff7a7), author: Nasreddine Bencherchali (Nextron Systems)
- `proc_creation_win_7zip_password_compression.lucene` from [`rules/windows/process_creation/proc_creation_win_7zip_password_compression.yml`](https://github.com/SigmaHQ/sigma/blob/05d1031f537e830b76da53bae2400c5814c89165/rules/windows/process_creation/proc_creation_win_7zip_password_compression.yml) (9fbf5927-5261-4284-a71d-f681029ea574), author: frack113
- `proc_creation_win_acccheckconsole_execution.lucene` from [`rules/windows/process_creation/proc_creation_win_acccheckconsole_execution.yml`](https://github.com/SigmaHQ/sigma/blob/05d1031f537e830b76da53bae2400c5814c89165/rules/windows/process_creation/proc_creation_win_acccheckconsole_execution.yml) (0f6da907-5854-4be6-859a-e9958747b0aa), author: Florian Roth (Nextron Systems)
- `proc_creation_win_addinutil_suspicious_cmdline.lucene` from [`rules/windows/process_creation/proc_creation_win_addinutil_suspicious_cmdline.yml`](https://github.com/SigmaHQ/sigma/blob/05d1031f537e830b76da53bae2400c5814c89165/rules/windows/process_creation/proc_creation_win_addinutil_suspicious_cmdline.yml) (631b22a4-70f4-4e2f-9ea8-42f84d9df6d8), author: Nasreddine Bencherchali (Nextron Systems), Michael McKinley (@McKinleyMike), Tony Latteri (@TheLatteri)
- `proc_creation_win_addinutil_uncommon_child_process.lucene` from [`rules/windows/process_creation/proc_creation_win_addinutil_uncommon_child_process.yml`](https://github.com/SigmaHQ/sigma/blob/05d1031f537e830b76da53bae2400c5814c89165/rules/windows/process_creation/proc_creation_win_addinutil_uncommon_child_process.yml) (b5746143-59d6-4603-8d06-acbd60e166ee), author: Michael McKinley (@McKinleyMike), Tony Latteri (@TheLatteri)
- `proc_creation_win_addinutil_uncommon_cmdline.lucene` from [`rules/windows/process_creation/proc_creation_win_addinutil_uncommon_cmdline.yml`](https://github.com/SigmaHQ/sigma/blob/05d1031f537e830b76da53bae2400c5814c89165/rules/windows/process_creation/proc_creation_win_addinutil_uncommon_cmdline.yml) (4f2cd9b6-4a17-440f-bb2a-687abb65993a), author: Michael McKinley (@McKinleyMike), Tony Latteri (@TheLatteri)
- `proc_creation_win_addinutil_uncommon_dir_exec.lucene` from [`rules/windows/process_creation/proc_creation_win_addinutil_uncommon_dir_exec.yml`](https://github.com/SigmaHQ/sigma/blob/05d1031f537e830b76da53bae2400c5814c89165/rules/windows/process_creation/proc_creation_win_addinutil_uncommon_dir_exec.yml) (6120ac2a-a34b-42c0-a9bd-1fb9f459f348), author: Michael McKinley (@McKinleyMike), Tony Latteri (@TheLatteri)
- `proc_creation_win_adplus_memory_dump.lucene` from [`rules/windows/process_creation/proc_creation_win_adplus_memory_dump.yml`](https://github.com/SigmaHQ/sigma/blob/05d1031f537e830b76da53bae2400c5814c89165/rules/windows/process_creation/proc_creation_win_adplus_memory_dump.yml) (2f869d59-7f6a-4931-992c-cce556ff2d53), author: Nasreddine Bencherchali (Nextron Systems)
- `image_load_clfs_load.lucene` from [`rules/windows/image_load/image_load_clfs_load.yml`](https://github.com/SigmaHQ/sigma/blob/05d1031f537e830b76da53bae2400c5814c89165/rules/windows/image_load/image_load_clfs_load.yml) (fb4e2211-6d08-426b-8e6f-0d4a161e3b1d), author: X__Junior
- `image_load_cmstp_load_dll_from_susp_location.lucene` from [`rules/windows/image_load/image_load_cmstp_load_dll_from_susp_location.yml`](https://github.com/SigmaHQ/sigma/blob/05d1031f537e830b76da53bae2400c5814c89165/rules/windows/image_load/image_load_cmstp_load_dll_from_susp_location.yml) (75e508f7-932d-4ebc-af77-269237a84ce1), author: Nasreddine Bencherchali (Nextron Systems)
- `image_load_dll_amsi_suspicious_process.lucene` from [`rules/windows/image_load/image_load_dll_amsi_suspicious_process.yml`](https://github.com/SigmaHQ/sigma/blob/05d1031f537e830b76da53bae2400c5814c89165/rules/windows/image_load/image_load_dll_amsi_suspicious_process.yml) (6ec86d9e-912e-4726-91a2-209359b999b9), author: Nasreddine Bencherchali (Nextron Systems)
- `image_load_dll_credui_uncommon_process_load.lucene` from [`rules/windows/image_load/image_load_dll_credui_uncommon_process_load.yml`](https://github.com/SigmaHQ/sigma/blob/05d1031f537e830b76da53bae2400c5814c89165/rules/windows/image_load/image_load_dll_credui_uncommon_process_load.yml) (9ae01559-cf7e-4f8e-8e14-4c290a1b4784), author: Roberto Rodriguez (Cyb3rWard0g), OTR (Open Threat Research)
- `image_load_dll_pcre_dotnet_dll_load.lucene` from [`rules/windows/image_load/image_load_dll_pcre_dotnet_dll_load.yml`](https://github.com/SigmaHQ/sigma/blob/05d1031f537e830b76da53bae2400c5814c89165/rules/windows/image_load/image_load_dll_pcre_dotnet_dll_load.yml) (84b0a8f3-680b-4096-a45b-e9a89221727c), author: Roberto Rodriguez (Cyb3rWard0g), OTR (Open Threat Research)
- `image_load_dll_rstrtmgr_suspicious_load.lucene` from [`rules/windows/image_load/image_load_dll_rstrtmgr_suspicious_load.yml`](https://github.com/SigmaHQ/sigma/blob/05d1031f537e830b76da53bae2400c5814c89165/rules/windows/image_load/image_load_dll_rstrtmgr_suspicious_load.yml) (b48492dc-c5ef-4572-8dff-32bc241c15c8), author: Luc Génaux
- `image_load_dll_rstrtmgr_uncommon_load.lucene` from [`rules/windows/image_load/image_load_dll_rstrtmgr_uncommon_load.yml`](https://github.com/SigmaHQ/sigma/blob/05d1031f537e830b76da53bae2400c5814c89165/rules/windows/image_load/image_load_dll_rstrtmgr_uncommon_load.yml) (3669afd2-9891-4534-a626-e5cf03810a61), author: Luc Génaux
- `image_load_dll_sdiageng_load_by_msdt.lucene` from [`rules/windows/image_load/image_load_dll_sdiageng_load_by_msdt.yml`](https://github.com/SigmaHQ/sigma/blob/05d1031f537e830b76da53bae2400c5814c89165/rules/windows/image_load/image_load_dll_sdiageng_load_by_msdt.yml) (ec8c4047-fad9-416a-8c81-0f479353d7f6), author: Greg (rule)
- `file_event_win_adsi_cache_creation_by_uncommon_tool.lucene` from [`rules/windows/file/file_event/file_event_win_adsi_cache_creation_by_uncommon_tool.yml`](https://github.com/SigmaHQ/sigma/blob/05d1031f537e830b76da53bae2400c5814c89165/rules/windows/file/file_event/file_event_win_adsi_cache_creation_by_uncommon_tool.yml) (75bf09fa-1dd7-4d18-9af9-dd9e492562eb), author: xknow @xknow_infosec, Tim Shelton
- `file_event_win_advanced_ip_scanner.lucene` from [`rules/windows/file/file_event/file_event_win_advanced_ip_scanner.yml`](https://github.com/SigmaHQ/sigma/blob/05d1031f537e830b76da53bae2400c5814c89165/rules/windows/file/file_event/file_event_win_advanced_ip_scanner.yml) (fed85bf9-e075-4280-9159-fbe8a023d6fa), author: @ROxPinTeddy
- `file_event_win_anydesk_artefact.lucene` from [`rules/windows/file/file_event/file_event_win_anydesk_artefact.yml`](https://github.com/SigmaHQ/sigma/blob/05d1031f537e830b76da53bae2400c5814c89165/rules/windows/file/file_event/file_event_win_anydesk_artefact.yml) (0b9ad457-2554-44c1-82c2-d56a99c42377), author: frack113
- `file_event_win_anydesk_writing_susp_binaries.lucene` from [`rules/windows/file/file_event/file_event_win_anydesk_writing_susp_binaries.yml`](https://github.com/SigmaHQ/sigma/blob/05d1031f537e830b76da53bae2400c5814c89165/rules/windows/file/file_event/file_event_win_anydesk_writing_susp_binaries.yml) (2d367498-5112-4ae5-a06a-96e7bc33a211), author: Nasreddine Bencherchali (Nextron Systems)
- `file_event_win_arcsoc_susp_file_created.lucene` from [`rules/windows/file/file_event/file_event_win_arcsoc_susp_file_created.yml`](https://github.com/SigmaHQ/sigma/blob/05d1031f537e830b76da53bae2400c5814c89165/rules/windows/file/file_event/file_event_win_arcsoc_susp_file_created.yml) (e890acee-d488-420e-8f20-d9b19b3c3d43), author: Micah Babinski
- `file_event_win_aspnet_temp_files.lucene` from [`rules/windows/file/file_event/file_event_win_aspnet_temp_files.yml`](https://github.com/SigmaHQ/sigma/blob/05d1031f537e830b76da53bae2400c5814c89165/rules/windows/file/file_event/file_event_win_aspnet_temp_files.yml) (4c7f49ee-2638-43bb-b85b-ce676c30b260), author: Nasreddine Bencherchali (Nextron Systems)
- `file_event_win_bloodhound_collection.lucene` from [`rules/windows/file/file_event/file_event_win_bloodhound_collection.yml`](https://github.com/SigmaHQ/sigma/blob/05d1031f537e830b76da53bae2400c5814c89165/rules/windows/file/file_event/file_event_win_bloodhound_collection.yml) (02773bed-83bf-469f-b7ff-e676e7d78bab), author: C.J. May
- `file_event_win_comodo_itsm_potentially_suspicious_file_creation.lucene` from [`rules/windows/file/file_event/file_event_win_comodo_itsm_potentially_suspicious_file_creation.yml`](https://github.com/SigmaHQ/sigma/blob/05d1031f537e830b76da53bae2400c5814c89165/rules/windows/file/file_event/file_event_win_comodo_itsm_potentially_suspicious_file_creation.yml) (9e4b7d3a-6f2c-4e9a-8d1b-3c5e7a9f2b4d), author: @kostastsale
- `net_connection_win_domain_crypto_mining_pools.lucene` from [`rules/windows/network_connection/net_connection_win_domain_crypto_mining_pools.yml`](https://github.com/SigmaHQ/sigma/blob/05d1031f537e830b76da53bae2400c5814c89165/rules/windows/network_connection/net_connection_win_domain_crypto_mining_pools.yml) (fa5b1358-b040-4403-9868-15f7d9ab6329), author: Florian Roth (Nextron Systems), Nasreddine Bencherchali (Nextron Systems)
- `net_connection_win_domain_external_ip_lookup.lucene` from [`rules/windows/network_connection/net_connection_win_domain_external_ip_lookup.yml`](https://github.com/SigmaHQ/sigma/blob/05d1031f537e830b76da53bae2400c5814c89165/rules/windows/network_connection/net_connection_win_domain_external_ip_lookup.yml) (edf3485d-dac4-4d50-90e4-b0e5813f7e60), author: Janantha Marasinghe, Nasreddine Bencherchali (Nextron Systems)
- `net_connection_win_domain_ngrok_tunnel.lucene` from [`rules/windows/network_connection/net_connection_win_domain_ngrok_tunnel.yml`](https://github.com/SigmaHQ/sigma/blob/05d1031f537e830b76da53bae2400c5814c89165/rules/windows/network_connection/net_connection_win_domain_ngrok_tunnel.yml) (1d08ac94-400d-4469-a82f-daee9a908849), author: Florian Roth (Nextron Systems)
- `net_connection_win_domain_notion_api_susp_communication.lucene` from [`rules/windows/network_connection/net_connection_win_domain_notion_api_susp_communication.yml`](https://github.com/SigmaHQ/sigma/blob/05d1031f537e830b76da53bae2400c5814c89165/rules/windows/network_connection/net_connection_win_domain_notion_api_susp_communication.yml) (7e9cf7b6-e827-11ed-a05b-15959c120003), author: Gavin Knapp
- `net_connection_win_domain_telegram_api_non_browser_access.lucene` from [`rules/windows/network_connection/net_connection_win_domain_telegram_api_non_browser_access.yml`](https://github.com/SigmaHQ/sigma/blob/05d1031f537e830b76da53bae2400c5814c89165/rules/windows/network_connection/net_connection_win_domain_telegram_api_non_browser_access.yml) (c3dbbc9f-ef1d-470a-a90a-d343448d5875), author: Nasreddine Bencherchali (Nextron Systems)
- `net_connection_win_eqnedt.lucene` from [`rules/windows/network_connection/net_connection_win_eqnedt.yml`](https://github.com/SigmaHQ/sigma/blob/05d1031f537e830b76da53bae2400c5814c89165/rules/windows/network_connection/net_connection_win_eqnedt.yml) (a66bc059-c370-472c-a0d7-f8fd1bf9d583), author: Max Altgelt (Nextron Systems)
- `net_connection_win_notepad.lucene` from [`rules/windows/network_connection/net_connection_win_notepad.yml`](https://github.com/SigmaHQ/sigma/blob/05d1031f537e830b76da53bae2400c5814c89165/rules/windows/network_connection/net_connection_win_notepad.yml) (e81528db-fc02-45e8-8e98-4e84aba1f10b), author: EagleEye Team
- `net_connection_win_susp_outbound_mobsync_connection.lucene` from [`rules/windows/network_connection/net_connection_win_susp_outbound_mobsync_connection.yml`](https://github.com/SigmaHQ/sigma/blob/05d1031f537e830b76da53bae2400c5814c89165/rules/windows/network_connection/net_connection_win_susp_outbound_mobsync_connection.yml) (9f2cc74d-78af-4eb2-bb64-9cd1d292b87b), author: elhoim
- `registry_set_bginfo_custom_db.lucene` from [`rules/windows/registry/registry_set/registry_set_bginfo_custom_db.yml`](https://github.com/SigmaHQ/sigma/blob/05d1031f537e830b76da53bae2400c5814c89165/rules/windows/registry/registry_set/registry_set_bginfo_custom_db.yml) (53330955-dc52-487f-a3a2-da24dcff99b5), author: Nasreddine Bencherchali (Nextron Systems)
- `registry_set_change_sysmon_driver_altitude.lucene` from [`rules/windows/registry/registry_set/registry_set_change_sysmon_driver_altitude.yml`](https://github.com/SigmaHQ/sigma/blob/05d1031f537e830b76da53bae2400c5814c89165/rules/windows/registry/registry_set/registry_set_change_sysmon_driver_altitude.yml) (4916a35e-bfc4-47d0-8e25-a003d7067061), author: B.Talebi
- `registry_set_chrome_extension.lucene` from [`rules/windows/registry/registry_set/registry_set_chrome_extension.yml`](https://github.com/SigmaHQ/sigma/blob/05d1031f537e830b76da53bae2400c5814c89165/rules/windows/registry/registry_set/registry_set_chrome_extension.yml) (b64a026b-8deb-4c1d-92fd-98893209dff1), author: frack113
- `registry_set_comhijack_sdclt.lucene` from [`rules/windows/registry/registry_set/registry_set_comhijack_sdclt.yml`](https://github.com/SigmaHQ/sigma/blob/05d1031f537e830b76da53bae2400c5814c89165/rules/windows/registry/registry_set/registry_set_comhijack_sdclt.yml) (07743f65-7ec9-404a-a519-913db7118a8d), author: Omkar Gudhate
- `registry_set_create_minint_key.lucene` from [`rules/windows/registry/registry_set/registry_set_create_minint_key.yml`](https://github.com/SigmaHQ/sigma/blob/05d1031f537e830b76da53bae2400c5814c89165/rules/windows/registry/registry_set/registry_set_create_minint_key.yml) (8839e550-52d7-4958-9f2f-e13c1e736838), author: Swachchhanda Shrawan Poudel (Nextron Systems)
- `registry_set_defender_exclusions.lucene` from [`rules/windows/registry/registry_set/registry_set_defender_exclusions.yml`](https://github.com/SigmaHQ/sigma/blob/05d1031f537e830b76da53bae2400c5814c89165/rules/windows/registry/registry_set/registry_set_defender_exclusions.yml) (a982fc9c-6333-4ffb-a51d-addb04e8b529), author: Christian Burkard (Nextron Systems)
- `registry_set_dhcp_calloutdll.lucene` from [`rules/windows/registry/registry_set/registry_set_dhcp_calloutdll.yml`](https://github.com/SigmaHQ/sigma/blob/05d1031f537e830b76da53bae2400c5814c89165/rules/windows/registry/registry_set/registry_set_dhcp_calloutdll.yml) (9d3436ef-9476-4c43-acca-90ce06bdf33a), author: Dimitrios Slamaris
- `registry_set_dns_server_level_plugin_dll.lucene` from [`rules/windows/registry/registry_set/registry_set_dns_server_level_plugin_dll.yml`](https://github.com/SigmaHQ/sigma/blob/05d1031f537e830b76da53bae2400c5814c89165/rules/windows/registry/registry_set/registry_set_dns_server_level_plugin_dll.yml) (e61e8a88-59a9-451c-874e-70fcc9740d67), author: Florian Roth (Nextron Systems)

## Lucene parser tests — apache/lucene (Apache-2.0)

`lucene-queryparser/cases.tsv` holds every query string passed to the parser in Apache Lucene's [`TestQueryParser.java`](https://github.com/apache/lucene/blob/145d89cd30c38d25e39a0a2232cf00eee208b9cf/lucene/queryparser/src/test/org/apache/lucene/queryparser/classic/TestQueryParser.java) and [`QueryParserTestBase.java`](https://github.com/apache/lucene/blob/145d89cd30c38d25e39a0a2232cf00eee208b9cf/lucene/queryparser/src/test/org/apache/lucene/queryparser/util/QueryParserTestBase.java) at `apache/lucene@145d89cd30c38d25e39a0a2232cf00eee208b9cf` (release 10.5.2, Elasticsearch's pin), including the ones the tests expect to fail (`assertParseException`). Each line is `accept` or `reject` (what the Lucene 10.5.2 classic parser does with the string, leading wildcards allowed as in Elasticsearch), the query with `\t`, `\n`, `\r`, and `\\` escaped, and the file, line, and helper it came from. Apache License 2.0: [`lucene-queryparser/LICENSE.Apache-2.0.txt`](lucene-queryparser/LICENSE.Apache-2.0.txt), notice: [`lucene-queryparser/NOTICE.txt`](lucene-queryparser/NOTICE.txt). `crates/opentide-lucene/tests/lucene_queryparser_cases.rs` requires the engine to agree, and lists each exception with its reason.

## Kibana KQL — OpenSearch Dashboards kuery tests (Apache-2.0)

`kuery-opensearch-dashboards/cases.tsv` holds every string passed to `fromKueryExpression` or `fromLiteralExpression` in the `*.test.ts` files under [`src/plugins/data/common/opensearch_query/kuery/`](https://github.com/opensearch-project/OpenSearch-Dashboards/tree/f04c140417a3fbb14fd8391fee1807e225f021c9/src/plugins/data/common/opensearch_query/kuery) at `opensearch-project/OpenSearch-Dashboards@f04c140417a3fbb14fd8391fee1807e225f021c9` (tag 2.19.0; the code is the Apache-2.0 Kibana 7.10.2 fork). Each line is `accept` or `reject` (whether the test expects a throw), the query as a JSON string, and the file and line it came from. Kibana's current `grammar.peggy` gives the same verdict on every case. Apache License 2.0: [`kuery-opensearch-dashboards/LICENSE.Apache-2.0.txt`](kuery-opensearch-dashboards/LICENSE.Apache-2.0.txt), notice: [`kuery-opensearch-dashboards/NOTICE.txt`](kuery-opensearch-dashboards/NOTICE.txt). `crates/opentide-kuery/tests/opensearch_dashboards_cases.rs` requires the engine to agree, and gives each accepted query with a `:` outside quotes a fault twin (the first such `:` turned into `:)`) that must error.

## Falco — falcosecurity/rules and falcosecurity/plugins (Apache-2.0)

Licence text: [`LICENSE.Apache-2.0.txt`](LICENSE.Apache-2.0.txt). `falco/<source>/<rule>.falco` is the `condition` of one Falco default rule, unmodified, written by `scripts/engine/sync_falco_catalog.py --corpus`; `<rule>.broken.falco` is a modified copy with one injected fault (an unclosed value list after the first `and`, or a leading `(`), as Apache-2.0 §4(b) asks us to state. `crates/opentide-analysis/tests/external_falco.rs` requires every public condition to come out with no finding and every twin to report `falco_parse_error`.

- `syscall/`: `rules/falco_rules.yaml`, `rules/falco-incubating_rules.yaml`, `rules/falco-sandbox_rules.yaml` from falcosecurity/rules at `e7b066bfbc8d81226ca5fa3e95ffd4dee38a2428`
- `k8s_audit/`: `plugins/k8saudit/rules/k8s_audit_rules.yaml`, `aws_cloudtrail/`: `plugins/cloudtrail/rules/aws_cloudtrail_rules.yaml`, `okta/`: `plugins/okta/rules/okta_rules.yaml`, `github/`: `plugins/github/rules/github.yaml`, `gcp_auditlog/`: `plugins/gcpaudit/rules/gcp_auditlog_rules.yaml`, from falcosecurity/plugins at `9064e9d620538aebf32912fa00f6b9ef95d46a37`

`crates/testdata/workspaces/falco/objects/rules/` holds public Falco rules converted into opentide rules (`configurations.sysdig`, sysdig-1.0); each file names the rule it comes from. Their conditions and outputs are the public text (outputs shortened in a few); the blocks add their own macros, lists, and exceptions. `crates/opentide-analysis/tests/falco_rules.rs` checks them.

## CQL — CrowdStrike/logscale-community-content (Unlicense)

`cql/<source-dir>/<slug>.cql` is one CrowdStrike Query Language query from [CrowdStrike/logscale-community-content](https://github.com/CrowdStrike/logscale-community-content) at `77cfc4e314d40611fdbc354c80ed39c9548fa12c`, unmodified. It is the decoded value of a YAML `queryString` or parser `script`, the body of a Markdown code fence, or a whole `.logscale` file. `<source-dir>` is the repository's top-level directory (`next-gen-siem/` is `Next-Gen-SIEM/`), and `-l<n>` in a slug is the query's first line when its source file holds several. [`cql/FAULTS.toml`](cql/FAULTS.toml) gives each query's source file and line. Licence: the [Unlicense](https://github.com/CrowdStrike/logscale-community-content/blob/77cfc4e314d40611fdbc354c80ed39c9548fa12c/LICENSE) (public domain dedication, <https://unlicense.org>), which `CONTRIBUTING.md` says covers all contributions.

Selection: only parts of the repository under the root Unlicense. The sub-packages that ship their own `LICENSE` (MIT: `Log-Sources/CrowdStrike/FLTR/crowdstrike-fltrcore/` and `crowdstrike-fltrlolbins/`; Apache-2.0: `Log-Sources/Airlock/`, `Microsoft/Security-Overview/`, `Imperva/CloudWAF/`, `Cisco/ASA/`, `Cisco/Meraki-Systems-Manager/`, `Palo-Alto/PAN-Firewall-Parser-Only/`, `Google/ChromeEnterpriseSecurity/`, `00-Vendor-Template/`) are left out, and so are built package zips and `Misc/falcon-query-assets-archive.zip`. The Splunk side of `CrowdStrike-Query-Language-Map/Legacy-Event-Search/` is left out. The 45 queries were picked for coverage of the language: `correlate()` with `<=>`, Falcon hunting on `ProcessRollup2`, `DnsRequest`, `NetworkConnectIP4` and `UserLogon`, Next-Gen SIEM dashboards, `case`/`match` blocks, `defineTable`, `join`, `selfJoinFilter`, `match(file=)`, regexes with named groups and flags, `array:*`, `text:*` and `ioc:lookup`, saved searches (`$falcon/investigate:...()`, `$"..."()`), `?param` and `?{param=default}`, `//` and `/* */` comments, stats shorthand `[..]`, and parser scripts (four from `Parsers-Only/`, two from `Log-Sources/`). Only queries on which the engine reports nothing at all were taken. Queries the engine flags, with a removed function such as `rdns()`, a non-breaking space, or prose in a fence, are not in the set.

`<slug>.broken.cql` is the same query with one injected fault. The fault kinds are an unbalanced `(` or `{`, a dangling `and`, a `| https://` step, a misspelt function, a misspelt parameter, a second unnamed argument, a duplicated parameter, a removed required parameter, `order=down`, an unknown regex flag, free text after an aggregate, `x := f(..., as=y)`, and `<=>` outside `correlate()`. `FAULTS.toml` records each twin's fault and the code it must report. `crates/opentide-analysis/tests/external_cql.rs` requires every public query to produce no finding (`opentide_cql::analyze` and `analyze_query`), and every twin to report its code. It also requires at least 30 pairs, every fault kind, and a manifest that matches the files.


## YARA — ReversingLabs/reversinglabs-yara-rules (MIT) and Neo23x0/signature-base (Detection Rule License 1.1)

`yara/<source>/<file>` is one public YARA rules file, unmodified, written by `scripts/sync_yara_corpus.py`. `<file>.broken.<ext>` is a modified copy with one injected fault, which libyara 4.5.4 refuses: the last rule's closing `}` removed, `$opentide_undefined or` or `opentide_undefined or` put in front of the first condition, or `condition:` misspelt `conditon:`. `crates/opentide-yara/tests/external_corpus.rs` requires every public file to produce no finding under the libyara and the YARA-X dialects, and every twin to report an error.

Selection: files libyara 4.5.4 and YARA-X 1.23.0 both compile without a warning (no external variable), under 12 KB, spread over the repositories' categories. From signature-base, only files whose every `license` meta is the DRL 1.1 and that name no other licence or copyright: rules there under CC BY-NC 4.0, the Open Government Licence, BSD, Volexity's or CAPE's licence, and collections of third-party rules without a licence meta, are left out. Nothing GPL or Elastic License is vendored.

### reversinglabs/ — at `e0a0be54aa1e11ccfd6854e4f19e9476f328fd84`

Licence text: [`LICENSE.MIT-ReversingLabs.txt`](LICENSE.MIT-ReversingLabs.txt).

- `ByteCode.MSIL.Backdoor.AgentRacoon.yara` from `yara/backdoor/ByteCode.MSIL.Backdoor.AgentRacoon.yara`
- `ByteCode.MSIL.Backdoor.AsyncRAT.yara` from `yara/backdoor/ByteCode.MSIL.Backdoor.AsyncRAT.yara`
- `ByteCode.MSIL.Backdoor.LimeRAT.yara` from `yara/backdoor/ByteCode.MSIL.Backdoor.LimeRAT.yara`
- `ByteCode.MSIL.Backdoor.OrcusRAT.yara` from `yara/backdoor/ByteCode.MSIL.Backdoor.OrcusRAT.yara`
- `ByteCode.MSIL.Backdoor.ResolverRAT.yara` from `yara/backdoor/ByteCode.MSIL.Backdoor.ResolverRAT.yara`
- `Win32.Downloader.dlMarlboro.yara` from `yara/downloader/Win32.Downloader.dlMarlboro.yara`
- `Win32.Exploit.CVE20200601.yara` from `yara/exploit/Win32.Exploit.CVE20200601.yara`
- `ByteCode.MSIL.Infostealer.GomorrahStealer.yara` from `yara/infostealer/ByteCode.MSIL.Infostealer.GomorrahStealer.yara`
- `Win32.Infostealer.MultigrainPOS.yara` from `yara/infostealer/Win32.Infostealer.MultigrainPOS.yara`
- `Win32.Infostealer.ProjectHookPOS.yara` from `yara/infostealer/Win32.Infostealer.ProjectHookPOS.yara`
- `Win32.PUA.Domaiq.yara` from `yara/pua/Win32.PUA.Domaiq.yara`
- `ByteCode.MSIL.Ransomware.Apis.yara` from `yara/ransomware/ByteCode.MSIL.Ransomware.Apis.yara`
- `ByteCode.MSIL.Ransomware.ChupaCabra.yara` from `yara/ransomware/ByteCode.MSIL.Ransomware.ChupaCabra.yara`
- `ByteCode.MSIL.Ransomware.Cring.yara` from `yara/ransomware/ByteCode.MSIL.Ransomware.Cring.yara`
- `ByteCode.MSIL.Ransomware.Dusk.yara` from `yara/ransomware/ByteCode.MSIL.Ransomware.Dusk.yara`
- `ByteCode.MSIL.Ransomware.EAF.yara` from `yara/ransomware/ByteCode.MSIL.Ransomware.EAF.yara`
- `Linux.Rootkit.Pumakit.yara` from `yara/rootkit/Linux.Rootkit.Pumakit.yara`
- `Linux.Trojan.AcidRain.yara` from `yara/trojan/Linux.Trojan.AcidRain.yara`
- `Linux.Trojan.BiBiWiper.yara` from `yara/trojan/Linux.Trojan.BiBiWiper.yara`
- `Win32.Trojan.BiBiWiper.yara` from `yara/trojan/Win32.Trojan.BiBiWiper.yara`
- `Win32.Trojan.CaddyWiper.yara` from `yara/trojan/Win32.Trojan.CaddyWiper.yara`
- `Linux.Virus.Vit.yara` from `yara/virus/Linux.Virus.Vit.yara`
- `Win32.Virus.Awfull.yara` from `yara/virus/Win32.Virus.Awfull.yara`
- `Win32.Virus.Cmay.yara` from `yara/virus/Win32.Virus.Cmay.yara`
- `Win32.Virus.DeadCode.yara` from `yara/virus/Win32.Virus.DeadCode.yara`

### signature-base/ — at `de3c7252c22b3376352b5a68defa46459a12a693`

The rules are shared under the Detection Rule License 1.1: [`LICENSE.DRL-1.1.md`](LICENSE.DRL-1.1.md). Each public file is unmodified, so every rule keeps the attribution meta (`author`, `reference`) the licence requires; its `.broken.` twin is a modified copy with one injected fault, as described above.

- `apt_aa19_024a.yar` from `yara/apt_aa19_024a.yar`
- `apt_agent_btz.yar` from `yara/apt_agent_btz.yar`
- `bkdr_xz_util_cve_2024_3094.yar` from `yara/bkdr_xz_util_cve_2024_3094.yar`
- `crime_academic_data_centers_camp_may20.yar` from `yara/crime_academic_data_centers_camp_may20.yar`
- `crime_andromeda_jun17.yar` from `yara/crime_andromeda_jun17.yar`
- `expl_adselfservice_cve_2021_40539.yar` from `yara/expl_adselfservice_cve_2021_40539.yar`
- `expl_cleo_dec24.yar` from `yara/expl_cleo_dec24.yar`
- `exploit_cve_2014_4076.yar` from `yara/exploit_cve_2014_4076.yar`
- `gen_Excel4Macro_Sharpshooter.yar` from `yara/gen_Excel4Macro_Sharpshooter.yar`
- `general_officemacros.yar` from `yara/general_officemacros.yar`
- `generic_cryptors.yar` from `yara/generic_cryptors.yar`
- `hktl_badsuccessor_helper_may25.yar` from `yara/hktl_badsuccessor_helper_may25.yar`
- `htkl_blue_hammer_tool.yar` from `yara/htkl_blue_hammer_tool.yar`
- `log_teamviewer_keyboard_layouts.yar` from `yara/log_teamviewer_keyboard_layouts.yar`
- `lotusblossom_notepad_exploitation.yar` from `yara/lotusblossom_notepad_exploitation.yar`
- `mal_avemaria_rat.yar` from `yara/mal_avemaria_rat.yar`
- `pua_cryptocoin_miner.yar` from `yara/pua_cryptocoin_miner.yar`
- `pup_lightftp.yar` from `yara/pup_lightftp.yar`
- `react_pocs_indicators_dec25.yar` from `yara/react_pocs_indicators_dec25.yar`
- `seaspy_backdoor_jan25.yar` from `yara/seaspy_backdoor_jan25.yar`
- `susp_aur_packages.yar` from `yara/susp_aur_packages.yar`
- `threat_compromised_daemon_tools_lite_may26.yar` from `yara/threat_compromised_daemon_tools_lite_may26.yar`
- `vul_backdoor_antitheftweb.yar` from `yara/vul_backdoor_antitheftweb.yar`
- `vuln_erlang_otp_ssh_cve_2025_32433.yar` from `yara/vuln_erlang_otp_ssh_cve_2025_32433.yar`
- `webshell_regeorg.yar` from `yara/webshell_regeorg.yar`

## Exabeam Query Language — written for opentide (EUPL-1.2)

`exabeam/<name>.<profile>.exabeam` is a query written for this repository, not copied: Exabeam's own published content (ExabeamLabs/new-scale-content-hub) may not be redistributed, so it is measured locally (`crates/opentide-exabeam/tests/content_hub.rs`, `docs/EXABEAM.md`) and never vendored. The queries are realistic detections and hunts in the forms Exabeam's rules use (activity types, lists, CIDR blocks and ranges, context tables, `RGX`/`WLD` patterns, `SELECT` … `GROUP-BY`, `FOREACH`, `RGX_EXTRACT`), written with the Common Information Model's field names; `<profile>` is `rule` (a correlation-rule sequence) or `search` (a hunt). `<name>.broken.<profile>.exabeam` is the same query with one injected fault, which the specification's reference checker reports too. [`exabeam/FAULTS.toml`](exabeam/FAULTS.toml) records each twin's fault and code. `crates/opentide-analysis/tests/external_exabeam.rs` requires every query to produce no finding under its profile, every twin to report its code, and a manifest that matches the files.

## YARA-L — chronicle/detection-rules (Apache-2.0)

Licence text: [`LICENSE.Apache-2.0.txt`](LICENSE.Apache-2.0.txt). 79 community rules from `chronicle/detection-rules@a49c3752f3f013e9ead85c7430b8f39369efacbf`, unmodified, each with a `.broken.` twin (a modified copy with one injected fault). The list, and how each twin is made, is [`yaral/SOURCES.md`](yaral/SOURCES.md); `crates/opentide-yaral/tests/external_corpus.rs` requires every public rule to parse with no error but its listed exceptions, and every twin to have an error.

## Datadog search syntax — Datadog's own published queries (BSD-3-Clause, Apache-2.0)

`datadog/published.jsonl` holds 2,895 literal log-search queries that Datadog publishes, one JSON
object per line: `query`, `context` (`siem_rule`, `monitor`, `saved_view`, `dashboard`,
`doc_example`, `api_example`, `op`, `suppression`, `signal_search`, `other` for pipeline and
index filters), `licence` and `source` (a GitHub URL pinned to a commit). They are copied
unmodified. They were gathered for `docs/internal/rfc-datadog-cloud-siem.md` (§11) and are the
conformance corpus of the `datadog` language.

`datadog/broken.jsonl` holds twelve twins, one per fault kind, each a published query (`line`)
with one injected fault and the code it must raise; `datadog/EXCEPTIONS.toml` lists the published
queries the engine refuses, each with its reason.
`crates/opentide-analysis/tests/external_datadog.rs` holds both.

| Source | Licence | Licence text | Queries |
|---|---|---|--:|
| DataDog/integrations-core@640a412b | BSD-3-Clause | [`LICENSE.BSD-3-Clause-Datadog-integrations-core.txt`](LICENSE.BSD-3-Clause-Datadog-integrations-core.txt) | 1,862 |
| DataDog/integrations-extras@b9990cf6 | BSD-3-Clause | [`LICENSE.BSD-3-Clause-Datadog-integrations-extras.txt`](LICENSE.BSD-3-Clause-Datadog-integrations-extras.txt) | 437 |
| DataDog/documentation@12f7b8d3 | BSD-3-Clause | [`LICENSE.BSD-3-Clause-Datadog-documentation.txt`](LICENSE.BSD-3-Clause-Datadog-documentation.txt) | 501 |
| DataDog/datadog-api-client-python@7a0ca951, datadog-security-playground@32b896ac, security-agent-policies@90d51964 | Apache-2.0 | [`LICENSE.Apache-2.0.txt`](LICENSE.Apache-2.0.txt) | 95 |

Not vendored, and measured from a local checkout instead:

- the 95 queries in the Terraform provider's docs and tests (MPL-2.0);
- the 239 queries in the Datadog blog and Security Labs (Datadog's site terms);
- the default rules recorded in the Terraform provider's test cassettes (Datadog's own content).

Set aside, because they are not log search:

- templated dashboard queries (`$var`, `{{…}}`);
- Monitor Summary searches (`manage_status` widgets);
- event-stream filters, which use the legacy events syntax.

## S1QL — Sentinel-One/detection-as-code (MIT)

Licence text: [`s1ql/LICENSE.MIT-SentinelOne-detection-as-code.txt`](s1ql/LICENSE.MIT-SentinelOne-detection-as-code.txt). Twelve STAR rule bodies (the `events` rules' `s1ql` and the `correlation` rules' sub-queries) from `Sentinel-One/detection-as-code@f5b1adeae44be4a78df58b80a00641ca8b963ed1`, unmodified, each with a `.broken.` twin (a modified copy with one injected fault). The list, and each twin's fault and code, are in [`s1ql/SOURCES.md`](s1ql/SOURCES.md) and [`s1ql/FAULTS.toml`](s1ql/FAULTS.toml); `scripts/engine/sync_s1ql_corpus.py` writes them.
