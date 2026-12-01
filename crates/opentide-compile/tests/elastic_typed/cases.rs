/// Each case: its name, the `configurations.elastic` block as a rule writes it
/// (its keys out of the model's order), and the compact body compiled from it for
/// a tenant with `index`, `tags` and suppression, as the compiler sent it before
/// it read the block through the model.
const CASES: &[(&str, &str, &str)] = &[
    (
        "query, every common field",
        r####"    status: STAGING
    query: |
      process.name: "cmd.exe"
    type: query
    name: Typed elastic
    language: lucene
    index: [winlogbeat-*, logs-*]
    filters:
      - field: host.name
        value: srv
      - negate: true
        value: x
        field: user.name
      - meta: {key: a, negate: false}
        query: {match_all: {}}
        value: ignored
      - {}
    scheduling:
      max_alerts: 50
      lookback: 2m
      interval: 10m
    severity:
      mapping:
        - severity: high
          value: root
          field: user.name
        - field: a
          value: b
          operator: equals
          severity: low
      default: Critical
    risk:
      mapping:
        - field: risk.score
        - value: ''
          field: x
          operator: equals
      score: 80
    suppression:
      missing_fields_strategy: doNotSuppress
      duration: 1h
      group_by: [host.name, user.name]
    highlighted_fields: [host.name, user.name]
    required_fields:
      - {type: keyword, name: z.field}
      - {type: ip, name: a.field}
      - {type: long, name: z.field}
    integration:
      - windows
      - {version: ^2.0.0, integration: security, package: endpoint}
      - {package: aws}
    guide:
      setup: |
        Install it.
      investigation: |
        Check the host.
    false_positives: [Admin work, Patching]
    tags: [soc, Windows]
    exceptions:
      lists:
        - {type: detection, namespace_type: single, list_id: l1, id: i1}
      endpoint: true
    building_block: true
    overrides:
      disable_fallback: true
      timestamp: event.ingested
      name: rule.title
    actions:
      respond:
        - endpoint: kill-process
        - {endpoint: isolate, comment: Contain, field: host.id}
        - endpoint: suspend-process
          field: process.pid
        - osquery: {query: select 1}
      notify:
        - {id: abc, action_type_id: .slack, group: default, params: {message: hi}}
      timeline:
        title: Template
        id: t1
"####,
        r####"{"rule_id":"00000000-0000-4000-8099-000000000182","type":"query","name":"Typed elastic","description":"A rule.","enabled":true,"severity":"critical","risk_score":80,"interval":"10m","from":"now-12m","to":"now","language":"lucene","query":"process.name: \"cmd.exe\"","index":["winlogbeat-*","logs-*"],"filters":[{"meta":{"key":"host.name","negate":false,"disabled":false,"type":"phrase","params":{"query":"srv"}},"query":{"match_phrase":{"host.name":"srv"}}},{"meta":{"key":"user.name","negate":true,"disabled":false,"type":"phrase","params":{"query":"x"}},"query":{"match_phrase":{"user.name":"x"}}},{"value":"ignored","negate":false,"meta":{"key":"a","negate":false},"query":{"match_all":{}}},{"negate":false}],"severity_mapping":[{"field":"user.name","value":"root","operator":"equals","severity":"high"},{"field":"a","value":"b","operator":"equals","severity":"low"}],"risk_score_mapping":[{"field":"risk.score","operator":"equals","value":""},{"field":"x","operator":"equals","value":""}],"rule_name_override":"rule.title","timestamp_override":"event.ingested","timestamp_override_fallback_disabled":true,"actions":[{"id":"abc","action_type_id":".slack","group":"default","params":{"message":"hi"}}],"response_actions":[{"action_type_id":".endpoint","params":{"command":"kill-process","config":{"field":"process.entity_id","overwrite":true}}},{"action_type_id":".endpoint","params":{"command":"isolate","comment":"Contain","config":{"field":"host.id","overwrite":false}}},{"action_type_id":".endpoint","params":{"command":"suspend-process","config":{"field":"process.pid","overwrite":false}}},{"action_type_id":".osquery","params":{"query":"select 1"}}],"timeline_id":"t1","timeline_title":"Template","max_signals":50,"alert_suppression":{"group_by":["host.name","user.name"],"duration":{"value":1,"unit":"h"},"missing_fields_strategy":"doNotSuppress"},"investigation_fields":{"field_names":["host.name","user.name"]},"required_fields":[{"name":"a.field","type":"ip"},{"name":"z.field","type":"keyword"},{"name":"z.field","type":"long"}],"related_integrations":[{"package":"windows","version":"*"},{"package":"endpoint","integration":"security","version":"^2.0.0"},{"package":"aws","version":"*"}],"setup":"Install it.","false_positives":["Admin work","Patching"],"building_block_type":"default","exceptions_list":[{"id":"i1","list_id":"l1","namespace_type":"single","type":"detection"},{"id":"endpoint_list","list_id":"endpoint_list","namespace_type":"agnostic","type":"endpoint"}],"tags":["opentide","soc","Windows"],"author":["Ana","Bo"],"references":["https://example.test/a","https://example.test/b"],"note":"Check the host.","threat":[{"framework":"MITRE ATT&CK","tactic":{"id":"TA0002","name":"Execution","reference":"https://attack.mitre.org/tactics/TA0002/"},"technique":[{"id":"T1059","name":"Command and Scripting Interpreter","reference":"https://attack.mitre.org/techniques/T1059","subtechnique":[{"id":"T1059.001","name":"PowerShell","reference":"https://attack.mitre.org/techniques/T1059/001"}]}]},{"framework":"MITRE ATT&CK","tactic":{"id":"TA0006","name":"Credential Access","reference":"https://attack.mitre.org/tactics/TA0006/"},"technique":[{"id":"T1003","name":"OS Credential Dumping","reference":"https://attack.mitre.org/techniques/T1003"}]}]}"####,
    ),
    (
        "a tenant without suppression",
        r####"    status: STAGING
    type: query
    query: a:b
    suppression:
      group_by: [a]
"####,
        r####"{"rule_id":"00000000-0000-4000-8099-000000000182","type":"query","name":"Typed rule","description":"A rule.","enabled":true,"severity":"high","risk_score":73,"interval":"5m","from":"now-6m","to":"now","language":"kuery","query":"a:b","index":["tenant-*"],"tags":["opentide","soc"],"author":["Ana","Bo"],"references":["https://example.test/a","https://example.test/b"],"note":"Look at it.","threat":[{"framework":"MITRE ATT&CK","tactic":{"id":"TA0002","name":"Execution","reference":"https://attack.mitre.org/tactics/TA0002/"},"technique":[{"id":"T1059","name":"Command and Scripting Interpreter","reference":"https://attack.mitre.org/techniques/T1059","subtechnique":[{"id":"T1059.001","name":"PowerShell","reference":"https://attack.mitre.org/techniques/T1059/001"}]}]},{"framework":"MITRE ATT&CK","tactic":{"id":"TA0006","name":"Credential Access","reference":"https://attack.mitre.org/tactics/TA0006/"},"technique":[{"id":"T1003","name":"OS Credential Dumping","reference":"https://attack.mitre.org/techniques/T1003"}]}]}"####,
    ),
    (
        "data view, risk number, severity text",
        r####"    status: PRODUCTION
    type: query
    query: a:b
    data_view_id: dv-1
    risk: 33
    severity: medium
    scheduling: {}
"####,
        r####"{"rule_id":"00000000-0000-4000-8099-000000000182","type":"query","name":"Typed rule","description":"A rule.","enabled":true,"severity":"medium","risk_score":33,"interval":"5m","from":"now-6m","to":"now","language":"kuery","query":"a:b","data_view_id":"dv-1","tags":["opentide","soc"],"author":["Ana","Bo"],"references":["https://example.test/a","https://example.test/b"],"note":"Look at it.","threat":[{"framework":"MITRE ATT&CK","tactic":{"id":"TA0002","name":"Execution","reference":"https://attack.mitre.org/tactics/TA0002/"},"technique":[{"id":"T1059","name":"Command and Scripting Interpreter","reference":"https://attack.mitre.org/techniques/T1059","subtechnique":[{"id":"T1059.001","name":"PowerShell","reference":"https://attack.mitre.org/techniques/T1059/001"}]}]},{"framework":"MITRE ATT&CK","tactic":{"id":"TA0006","name":"Credential Access","reference":"https://attack.mitre.org/tactics/TA0006/"},"technique":[{"id":"T1003","name":"OS Credential Dumping","reference":"https://attack.mitre.org/techniques/T1003"}]}]}"####,
    ),
    (
        "disabled status, defaults only",
        r####"    status: DISABLED
    type: query
"####,
        r####"{"rule_id":"00000000-0000-4000-8099-000000000182","type":"query","name":"Typed rule","description":"A rule.","enabled":false,"severity":"high","risk_score":73,"interval":"5m","from":"now-6m","to":"now","language":"kuery","index":["tenant-*"],"tags":["opentide","soc"],"author":["Ana","Bo"],"references":["https://example.test/a","https://example.test/b"],"note":"Look at it.","threat":[{"framework":"MITRE ATT&CK","tactic":{"id":"TA0002","name":"Execution","reference":"https://attack.mitre.org/tactics/TA0002/"},"technique":[{"id":"T1059","name":"Command and Scripting Interpreter","reference":"https://attack.mitre.org/techniques/T1059","subtechnique":[{"id":"T1059.001","name":"PowerShell","reference":"https://attack.mitre.org/techniques/T1059/001"}]}]},{"framework":"MITRE ATT&CK","tactic":{"id":"TA0006","name":"Credential Access","reference":"https://attack.mitre.org/tactics/TA0006/"},"technique":[{"id":"T1003","name":"OS Credential Dumping","reference":"https://attack.mitre.org/techniques/T1003"}]}]}"####,
    ),
    (
        "threshold with cardinality",
        r####"    status: STAGING
    type: threshold
    query: a:b
    threshold:
      value: 5
      cardinality: {value: 3, field: user.name}
      field: [host.name]
    suppression:
      duration: 5m
"####,
        r####"{"rule_id":"00000000-0000-4000-8099-000000000182","type":"threshold","name":"Typed rule","description":"A rule.","enabled":true,"severity":"high","risk_score":73,"interval":"5m","from":"now-6m","to":"now","language":"kuery","query":"a:b","index":["tenant-*"],"threshold":{"field":["host.name"],"value":5,"cardinality":[{"field":"user.name","value":3}]},"alert_suppression":{"duration":{"value":5,"unit":"m"}},"tags":["opentide","soc"],"author":["Ana","Bo"],"references":["https://example.test/a","https://example.test/b"],"note":"Look at it.","threat":[{"framework":"MITRE ATT&CK","tactic":{"id":"TA0002","name":"Execution","reference":"https://attack.mitre.org/tactics/TA0002/"},"technique":[{"id":"T1059","name":"Command and Scripting Interpreter","reference":"https://attack.mitre.org/techniques/T1059","subtechnique":[{"id":"T1059.001","name":"PowerShell","reference":"https://attack.mitre.org/techniques/T1059/001"}]}]},{"framework":"MITRE ATT&CK","tactic":{"id":"TA0006","name":"Credential Access","reference":"https://attack.mitre.org/tactics/TA0006/"},"technique":[{"id":"T1003","name":"OS Credential Dumping","reference":"https://attack.mitre.org/techniques/T1003"}]}]}"####,
    ),
    (
        "threshold on no field",
        r####"    status: STAGING
    type: threshold
    query: a:b
    threshold: {value: 1}
"####,
        r####"{"rule_id":"00000000-0000-4000-8099-000000000182","type":"threshold","name":"Typed rule","description":"A rule.","enabled":true,"severity":"high","risk_score":73,"interval":"5m","from":"now-6m","to":"now","language":"kuery","query":"a:b","index":["tenant-*"],"threshold":{"field":[],"value":1},"tags":["opentide","soc"],"author":["Ana","Bo"],"references":["https://example.test/a","https://example.test/b"],"note":"Look at it.","threat":[{"framework":"MITRE ATT&CK","tactic":{"id":"TA0002","name":"Execution","reference":"https://attack.mitre.org/tactics/TA0002/"},"technique":[{"id":"T1059","name":"Command and Scripting Interpreter","reference":"https://attack.mitre.org/techniques/T1059","subtechnique":[{"id":"T1059.001","name":"PowerShell","reference":"https://attack.mitre.org/techniques/T1059/001"}]}]},{"framework":"MITRE ATT&CK","tactic":{"id":"TA0006","name":"Credential Access","reference":"https://attack.mitre.org/tactics/TA0006/"},"technique":[{"id":"T1003","name":"OS Credential Dumping","reference":"https://attack.mitre.org/techniques/T1003"}]}]}"####,
    ),
    (
        "new terms",
        r####"    status: STAGING
    type: new_terms
    query: a:b
    new_terms:
      history_window_start: 7d
      fields: [user.name]
    suppression:
      group_by: [user.name]
      duration: 30s
"####,
        r####"{"rule_id":"00000000-0000-4000-8099-000000000182","type":"new_terms","name":"Typed rule","description":"A rule.","enabled":true,"severity":"high","risk_score":73,"interval":"5m","from":"now-6m","to":"now","language":"kuery","query":"a:b","index":["tenant-*"],"new_terms_fields":["user.name"],"history_window_start":"now-7d","alert_suppression":{"group_by":["user.name"],"duration":{"value":30,"unit":"s"},"missing_fields_strategy":"suppress"},"tags":["opentide","soc"],"author":["Ana","Bo"],"references":["https://example.test/a","https://example.test/b"],"note":"Look at it.","threat":[{"framework":"MITRE ATT&CK","tactic":{"id":"TA0002","name":"Execution","reference":"https://attack.mitre.org/tactics/TA0002/"},"technique":[{"id":"T1059","name":"Command and Scripting Interpreter","reference":"https://attack.mitre.org/techniques/T1059","subtechnique":[{"id":"T1059.001","name":"PowerShell","reference":"https://attack.mitre.org/techniques/T1059/001"}]}]},{"framework":"MITRE ATT&CK","tactic":{"id":"TA0006","name":"Credential Access","reference":"https://attack.mitre.org/tactics/TA0006/"},"technique":[{"id":"T1003","name":"OS Credential Dumping","reference":"https://attack.mitre.org/techniques/T1003"}]}]}"####,
    ),
    (
        "eql",
        r####"    status: STAGING
    type: eql
    query: "process where true  \n"
    eql:
      tiebreaker_field: event.sequence
      timestamp_field: '@timestamp'
      event_category_override: event.action
    index: [a-*]
    filters:
      - {field: f, value: v}
"####,
        r####"{"rule_id":"00000000-0000-4000-8099-000000000182","type":"eql","name":"Typed rule","description":"A rule.","enabled":true,"severity":"high","risk_score":73,"interval":"5m","from":"now-6m","to":"now","language":"eql","query":"process where true","index":["a-*"],"filters":[{"meta":{"key":"f","negate":false,"disabled":false,"type":"phrase","params":{"query":"v"}},"query":{"match_phrase":{"f":"v"}}}],"timestamp_field":"@timestamp","event_category_override":"event.action","tiebreaker_field":"event.sequence","tags":["opentide","soc"],"author":["Ana","Bo"],"references":["https://example.test/a","https://example.test/b"],"note":"Look at it.","threat":[{"framework":"MITRE ATT&CK","tactic":{"id":"TA0002","name":"Execution","reference":"https://attack.mitre.org/tactics/TA0002/"},"technique":[{"id":"T1059","name":"Command and Scripting Interpreter","reference":"https://attack.mitre.org/techniques/T1059","subtechnique":[{"id":"T1059.001","name":"PowerShell","reference":"https://attack.mitre.org/techniques/T1059/001"}]}]},{"framework":"MITRE ATT&CK","tactic":{"id":"TA0006","name":"Credential Access","reference":"https://attack.mitre.org/tactics/TA0006/"},"technique":[{"id":"T1003","name":"OS Credential Dumping","reference":"https://attack.mitre.org/techniques/T1003"}]}]}"####,
    ),
    (
        "esql",
        r####"    status: STAGING
    type: esql
    query: from logs-* | limit 10
    index: [ignored-*]
    filters:
      - {field: f, value: v}
    suppression:
      group_by: [host.name]
"####,
        r####"{"rule_id":"00000000-0000-4000-8099-000000000182","type":"esql","name":"Typed rule","description":"A rule.","enabled":true,"severity":"high","risk_score":73,"interval":"5m","from":"now-6m","to":"now","language":"esql","query":"from logs-* | limit 10","alert_suppression":{"group_by":["host.name"],"missing_fields_strategy":"suppress"},"tags":["opentide","soc"],"author":["Ana","Bo"],"references":["https://example.test/a","https://example.test/b"],"note":"Look at it.","threat":[{"framework":"MITRE ATT&CK","tactic":{"id":"TA0002","name":"Execution","reference":"https://attack.mitre.org/tactics/TA0002/"},"technique":[{"id":"T1059","name":"Command and Scripting Interpreter","reference":"https://attack.mitre.org/techniques/T1059","subtechnique":[{"id":"T1059.001","name":"PowerShell","reference":"https://attack.mitre.org/techniques/T1059/001"}]}]},{"framework":"MITRE ATT&CK","tactic":{"id":"TA0006","name":"Credential Access","reference":"https://attack.mitre.org/tactics/TA0006/"},"technique":[{"id":"T1003","name":"OS Credential Dumping","reference":"https://attack.mitre.org/techniques/T1003"}]}]}"####,
    ),
    (
        "indicator match",
        r####"    status: STAGING
    type: threat_match
    query: a:b
    threat:
      indicator_path: threat.indicator
      mapping:
        - entries:
            - {value: ioc.ip, field: source.ip, negate: true}
            - {value: ioc.dom, field: dns.name, type: mapping}
        - entries:
            - {field: url.full, value: ioc.url}
      filters:
        - {field: tf, value: tv, negate: true}
        - {meta: {m: 1}, query: {match_all: {}}}
        - {field: only}
      language: lucene
      query: ioc:true
      index: [ti-*]
"####,
        r####"{"rule_id":"00000000-0000-4000-8099-000000000182","type":"threat_match","name":"Typed rule","description":"A rule.","enabled":true,"severity":"high","risk_score":73,"interval":"5m","from":"now-6m","to":"now","language":"kuery","query":"a:b","index":["tenant-*"],"threat_index":["ti-*"],"threat_query":"ioc:true","threat_language":"lucene","threat_filters":[{"meta":{"key":"tf","negate":true,"disabled":false,"type":"phrase","params":{"query":"tv"}},"query":{"match_phrase":{"tf":"tv"}}},{"meta":{"m":1},"query":{"match_all":{}}},{"meta":{"key":"only","negate":false,"disabled":false,"type":"phrase","params":{"query":null}},"query":{"match_phrase":{"only":null}}}],"threat_indicator_path":"threat.indicator","threat_mapping":[{"entries":[{"type":"mapping","field":"source.ip","value":"ioc.ip","negate":true},{"type":"mapping","field":"dns.name","value":"ioc.dom"}]},{"entries":[{"type":"mapping","field":"url.full","value":"ioc.url"}]}],"tags":["opentide","soc"],"author":["Ana","Bo"],"references":["https://example.test/a","https://example.test/b"],"note":"Look at it.","threat":[{"framework":"MITRE ATT&CK","tactic":{"id":"TA0002","name":"Execution","reference":"https://attack.mitre.org/tactics/TA0002/"},"technique":[{"id":"T1059","name":"Command and Scripting Interpreter","reference":"https://attack.mitre.org/techniques/T1059","subtechnique":[{"id":"T1059.001","name":"PowerShell","reference":"https://attack.mitre.org/techniques/T1059/001"}]}]},{"framework":"MITRE ATT&CK","tactic":{"id":"TA0006","name":"Credential Access","reference":"https://attack.mitre.org/tactics/TA0006/"},"technique":[{"id":"T1003","name":"OS Credential Dumping","reference":"https://attack.mitre.org/techniques/T1003"}]}]}"####,
    ),
    (
        "machine learning, one job",
        r####"    status: STAGING
    type: machine_learning
    query: ignored
    machine_learning: {anomaly_threshold: 50, job_id: rare_process}
"####,
        r####"{"rule_id":"00000000-0000-4000-8099-000000000182","type":"machine_learning","name":"Typed rule","description":"A rule.","enabled":true,"severity":"high","risk_score":73,"interval":"5m","from":"now-6m","to":"now","machine_learning_job_id":"rare_process","anomaly_threshold":50,"tags":["opentide","soc"],"author":["Ana","Bo"],"references":["https://example.test/a","https://example.test/b"],"note":"Look at it.","threat":[{"framework":"MITRE ATT&CK","tactic":{"id":"TA0002","name":"Execution","reference":"https://attack.mitre.org/tactics/TA0002/"},"technique":[{"id":"T1059","name":"Command and Scripting Interpreter","reference":"https://attack.mitre.org/techniques/T1059","subtechnique":[{"id":"T1059.001","name":"PowerShell","reference":"https://attack.mitre.org/techniques/T1059/001"}]}]},{"framework":"MITRE ATT&CK","tactic":{"id":"TA0006","name":"Credential Access","reference":"https://attack.mitre.org/tactics/TA0006/"},"technique":[{"id":"T1003","name":"OS Credential Dumping","reference":"https://attack.mitre.org/techniques/T1003"}]}]}"####,
    ),
    (
        "machine learning, two jobs",
        r####"    status: STAGING
    type: machine_learning
    machine_learning: {job_id: [a, b], anomaly_threshold: 75}
"####,
        r####"{"rule_id":"00000000-0000-4000-8099-000000000182","type":"machine_learning","name":"Typed rule","description":"A rule.","enabled":true,"severity":"high","risk_score":73,"interval":"5m","from":"now-6m","to":"now","machine_learning_job_id":["a","b"],"anomaly_threshold":75,"tags":["opentide","soc"],"author":["Ana","Bo"],"references":["https://example.test/a","https://example.test/b"],"note":"Look at it.","threat":[{"framework":"MITRE ATT&CK","tactic":{"id":"TA0002","name":"Execution","reference":"https://attack.mitre.org/tactics/TA0002/"},"technique":[{"id":"T1059","name":"Command and Scripting Interpreter","reference":"https://attack.mitre.org/techniques/T1059","subtechnique":[{"id":"T1059.001","name":"PowerShell","reference":"https://attack.mitre.org/techniques/T1059/001"}]}]},{"framework":"MITRE ATT&CK","tactic":{"id":"TA0006","name":"Credential Access","reference":"https://attack.mitre.org/tactics/TA0006/"},"technique":[{"id":"T1003","name":"OS Credential Dumping","reference":"https://attack.mitre.org/techniques/T1003"}]}]}"####,
    ),
    (
        "empty lists and nulls",
        r####"    status: STAGING
    type: query
    query: a:b
    index: []
    filters: []
    highlighted_fields: []
    required_fields: []
    integration: []
    false_positives: []
    tags: []
    exceptions: {lists: []}
    actions: {notify: [], respond: []}
    severity: {default: ''}
    risk: {}
    language: null
    suppression: null
    guide: {setup: '', investigation: ''}
    overrides: {}
"####,
        r####"{"rule_id":"00000000-0000-4000-8099-000000000182","type":"query","name":"Typed rule","description":"A rule.","enabled":true,"severity":"high","risk_score":73,"interval":"5m","from":"now-6m","to":"now","language":"kuery","query":"a:b","index":["tenant-*"],"filters":[],"actions":[],"response_actions":[],"tags":["opentide","soc"],"author":["Ana","Bo"],"references":["https://example.test/a","https://example.test/b"],"note":"Look at it.","threat":[{"framework":"MITRE ATT&CK","tactic":{"id":"TA0002","name":"Execution","reference":"https://attack.mitre.org/tactics/TA0002/"},"technique":[{"id":"T1059","name":"Command and Scripting Interpreter","reference":"https://attack.mitre.org/techniques/T1059","subtechnique":[{"id":"T1059.001","name":"PowerShell","reference":"https://attack.mitre.org/techniques/T1059/001"}]}]},{"framework":"MITRE ATT&CK","tactic":{"id":"TA0006","name":"Credential Access","reference":"https://attack.mitre.org/tactics/TA0006/"},"technique":[{"id":"T1003","name":"OS Credential Dumping","reference":"https://attack.mitre.org/techniques/T1003"}]}]}"####,
    ),
    (
        "an empty name",
        r####"    status: STAGING
    type: query
    name: ''
    query: a:b
"####,
        r####"{"rule_id":"00000000-0000-4000-8099-000000000182","type":"query","name":"Typed rule","description":"A rule.","enabled":true,"severity":"high","risk_score":73,"interval":"5m","from":"now-6m","to":"now","language":"kuery","query":"a:b","index":["tenant-*"],"tags":["opentide","soc"],"author":["Ana","Bo"],"references":["https://example.test/a","https://example.test/b"],"note":"Look at it.","threat":[{"framework":"MITRE ATT&CK","tactic":{"id":"TA0002","name":"Execution","reference":"https://attack.mitre.org/tactics/TA0002/"},"technique":[{"id":"T1059","name":"Command and Scripting Interpreter","reference":"https://attack.mitre.org/techniques/T1059","subtechnique":[{"id":"T1059.001","name":"PowerShell","reference":"https://attack.mitre.org/techniques/T1059/001"}]}]},{"framework":"MITRE ATT&CK","tactic":{"id":"TA0006","name":"Credential Access","reference":"https://attack.mitre.org/tactics/TA0006/"},"technique":[{"id":"T1003","name":"OS Credential Dumping","reference":"https://attack.mitre.org/techniques/T1003"}]}]}"####,
    ),
    (
        "values only a check of the model refuses",
        r####"    status: STAGING
    type: query
    query: a:b
    risk: {score: 101}
    scheduling: {interval: 1h, max_alerts: 0, lookback: 0m}
    actions:
      notify:
        - {params: {z: 1, a: 2.50, m: [b, a]}, group: default, id: x}
      respond:
        - {comment: c, endpoint: runscript, field: f}
"####,
        r####"{"rule_id":"00000000-0000-4000-8099-000000000182","type":"query","name":"Typed rule","description":"A rule.","enabled":true,"severity":"high","risk_score":101,"interval":"1h","from":"now-1h","to":"now","language":"kuery","query":"a:b","index":["tenant-*"],"actions":[{"params":{"z":1,"a":2.5,"m":["b","a"]},"group":"default","id":"x"}],"response_actions":[{"action_type_id":".endpoint","params":{"command":"runscript","comment":"c","config":{"field":"f","overwrite":false}}}],"max_signals":0,"tags":["opentide","soc"],"author":["Ana","Bo"],"references":["https://example.test/a","https://example.test/b"],"note":"Look at it.","threat":[{"framework":"MITRE ATT&CK","tactic":{"id":"TA0002","name":"Execution","reference":"https://attack.mitre.org/tactics/TA0002/"},"technique":[{"id":"T1059","name":"Command and Scripting Interpreter","reference":"https://attack.mitre.org/techniques/T1059","subtechnique":[{"id":"T1059.001","name":"PowerShell","reference":"https://attack.mitre.org/techniques/T1059/001"}]}]},{"framework":"MITRE ATT&CK","tactic":{"id":"TA0006","name":"Credential Access","reference":"https://attack.mitre.org/tactics/TA0006/"},"technique":[{"id":"T1003","name":"OS Credential Dumping","reference":"https://attack.mitre.org/techniques/T1003"}]}]}"####,
    ),
];
