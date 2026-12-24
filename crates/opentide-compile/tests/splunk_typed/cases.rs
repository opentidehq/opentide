/// Each case: its name, the `configurations.splunk` block as a rule writes it (its
/// keys out of the model's order), and the writes compiled from it for an
/// Enterprise Security tenant and for a plain one, one request a line, as the
/// compiler sent them before it read the block through the model.
const CASES: &[(&str, &str, &str)] = &[
    (
        "every field, keys out of the model's order",
        r####"    status: STAGING
    query: |
      index=main sourcetype=x | stats count by host
    advanced:
      action.custom.param.b: 2
      action.custom.param.a: 1.50
      action.custom.param.flag: true
      action.custom.param.off: false
      action.custom.param.empty:
      action.custom.param.text: hello
      alert.track: false
    correlation_search: true
    actions:
      email:
        include:
          trigger_time: true
          trigger_condition: false
          search_string: true
          results_link: false
        inline_results: true
        send_pdf: false
        send_csv: true
        content_type: html
        message: The body
        subject: The subject
        priority: high
        bcc: c@example.org
        cc: b@example.org
        to: a@example.org
      risk:
        threat_objects:
          - {type: domain, field: dns.name}
          - {field: src_ip, type: ip_address}
        risk_objects:
          - {score: 40, type: user, field: user}
          - {field: host, type: system, score: 60}
        message: Risky
      notable:
        security_domain: Endpoint
        drilldown: {search: index=x | where a, name: Drill}
        event: {description: Notable description, title: Notable title}
    trigger:
      throttling: {group_name: g, duration: 1h, fields: [host, user]}
      type: Once
      custom_condition: search count > 3
      severity: 5
      threshold: 7
      comparator: greater than
      condition: number of events
    scheduling:
      timerange: {latest: now, earliest: -2h@h, lookback: 90m}
      schedule: {custom_time: 09h15, frequency: 2h}
      expires: 2d
      type: Scheduled
"####,
        r####"es
POST https://splunk.example.org:8089/servicesNS/nobody/search/saved/searches/ {"name":"Typed rule - Rule","search":"index=main sourcetype=x | stats count by host","description":"A rule.\n\nopentide rule 00000000-0000-4000-8005-000000000902"}
POST https://splunk.example.org:8089/servicesNS/nobody/search/saved/searches/Typed%20rule%20-%20Rule {"search":"index=main sourcetype=x | stats count by host","alert.expires":"2d","cron_schedule":"15 */2 * * *","dispatch.earliest_time":"-2h@h","dispatch.latest_time":"now","alert_type":"number of events","alert_comparator":"greater than","alert_threshold":7,"alert.severity":5,"alert_condition":"search count > 3","alert.digest_mode":"true","alert.suppress.period":"1h","alert.suppress.fields":"host, user","alert.suppress.group_name":"g","action.correlationsearch.enabled":"true","action.correlationsearch.label":"Typed rule - Rule","action.correlationsearch.annotations.mitre_attack":"T1059.001, T1003","action.notable.param.rule_title":"Notable title","action.notable.param.rule_description":"Notable description","action.notable.param.drilldown_name":"Drill","action.notable.param.drilldown_search":"index=x | where a","action.notable.param.security_domain":"endpoint","action.risk.param._risk":"[{\"risk_object_field\":\"user\",\"risk_object_type\":\"user\",\"risk_score\":40},{\"risk_object_field\":\"host\",\"risk_object_type\":\"system\",\"risk_score\":60},{\"threat_object_field\":\"dns.name\",\"threat_object_type\":\"domain\"},{\"threat_object_field\":\"src_ip\",\"threat_object_type\":\"ip_address\"}]","action.risk.param._risk_message":"Risky","action.email.to":"a@example.org","action.email.cc":"b@example.org","action.email.bcc":"c@example.org","action.email.priority":"high","action.email.subject":"The subject","action.email.message.alert":"The body","action.email.content_type":"html","action.email.sendcsv":1,"action.email.sendpdf":0,"action.email.inline":1,"action.email.include.results_link":0,"action.email.include.search":1,"action.email.include.trigger":0,"action.email.include.trigger_time":1,"alert.managedBy":"","action.custom.param.b":"2","action.custom.param.a":"1.5","action.custom.param.flag":"1","action.custom.param.off":"0","action.custom.param.empty":"","action.custom.param.text":"hello","alert.track":"0","description":"A rule.\n\nopentide rule 00000000-0000-4000-8005-000000000902","action.notable":1,"action.risk":1,"action.email":1,"action.custom":1,"action.risk.param._risk_score":0}
POST https://splunk.example.org:8089/servicesNS/nobody/search/saved/searches/Typed%20rule%20-%20Rule {"search":"index=main sourcetype=x | stats count by host","alert.suppress":"true","is_scheduled":1,"actions":"notable, risk, email, custom"}
plain
POST https://splunk-plain.example.org:8089/servicesNS/nobody/search/saved/searches/ {"name":"Typed rule - Rule","search":"index=main sourcetype=x | stats count by host","description":"A rule.\n\nopentide rule 00000000-0000-4000-8005-000000000902"}
POST https://splunk-plain.example.org:8089/servicesNS/nobody/search/saved/searches/Typed%20rule%20-%20Rule {"search":"index=main sourcetype=x | stats count by host","alert.expires":"2d","cron_schedule":"15 */2 * * *","dispatch.earliest_time":"-2h@h","dispatch.latest_time":"now","alert_type":"number of events","alert_comparator":"greater than","alert_threshold":7,"alert.severity":5,"alert_condition":"search count > 3","alert.digest_mode":"true","alert.suppress.period":"1h","alert.suppress.fields":"host, user","alert.suppress.group_name":"g","action.correlationsearch.enabled":"true","action.correlationsearch.label":"Typed rule - Rule","action.correlationsearch.annotations.mitre_attack":"T1059.001, T1003","action.email.to":"a@example.org","action.email.cc":"b@example.org","action.email.bcc":"c@example.org","action.email.priority":"high","action.email.subject":"The subject","action.email.message.alert":"The body","action.email.content_type":"html","action.email.sendcsv":1,"action.email.sendpdf":0,"action.email.inline":1,"action.email.include.results_link":0,"action.email.include.search":1,"action.email.include.trigger":0,"action.email.include.trigger_time":1,"alert.managedBy":"","action.custom.param.b":"2","action.custom.param.a":"1.5","action.custom.param.flag":"1","action.custom.param.off":"0","action.custom.param.empty":"","action.custom.param.text":"hello","alert.track":"0","description":"A rule.\n\nopentide rule 00000000-0000-4000-8005-000000000902","action.email":1,"action.custom":1}
POST https://splunk-plain.example.org:8089/servicesNS/nobody/search/saved/searches/Typed%20rule%20-%20Rule {"search":"index=main sourcetype=x | stats count by host","alert.suppress":"true","is_scheduled":1,"actions":"email, custom"}"####,
    ),
    (
        "a cron, a lookback and a notable on a plain tenant",
        r####"    status: PRODUCTION
    query: index=main
    scheduling:
      schedule: {cron: '*/5 * * * *', frequency: 1h}
      timerange: {lookback: 1d}
    actions:
      notable: {event: {title: T}}
      email: {to: a@example.org}
"####,
        r####"es
POST https://splunk.example.org:8089/servicesNS/nobody/search/saved/searches/ {"name":"Typed rule - Rule","search":"index=main","description":"A rule.\n\nopentide rule 00000000-0000-4000-8005-000000000902"}
POST https://splunk.example.org:8089/servicesNS/nobody/search/saved/searches/Typed%20rule%20-%20Rule {"search":"index=main","cron_schedule":"*/5 * * * *","dispatch.earliest_time":"-1440m@m","alert.severity":5,"action.correlationsearch.enabled":"true","action.correlationsearch.label":"Typed rule - Rule","action.correlationsearch.annotations.mitre_attack":"T1059.001, T1003","action.notable.param.rule_title":"T","action.email.to":"a@example.org","alert.managedBy":"","alert.track":"default","alert.digest_mode":"modifier","description":"A rule.\n\nopentide rule 00000000-0000-4000-8005-000000000902","action.notable":1,"action.email":1}
POST https://splunk.example.org:8089/servicesNS/nobody/search/saved/searches/Typed%20rule%20-%20Rule {"search":"index=main","is_scheduled":1,"actions":"notable, email"}
plain
POST https://splunk-plain.example.org:8089/servicesNS/nobody/search/saved/searches/ {"name":"Typed rule","search":"index=main","description":"A rule.\n\nopentide rule 00000000-0000-4000-8005-000000000902"}
POST https://splunk-plain.example.org:8089/servicesNS/nobody/search/saved/searches/Typed%20rule {"search":"index=main","cron_schedule":"*/5 * * * *","dispatch.earliest_time":"-1440m@m","alert.severity":5,"action.email.to":"a@example.org","alert.managedBy":"","alert.track":"default","alert.digest_mode":"modifier","description":"A rule.\n\nopentide rule 00000000-0000-4000-8005-000000000902","action.email":1}
POST https://splunk-plain.example.org:8089/servicesNS/nobody/search/saved/searches/Typed%20rule {"search":"index=main","is_scheduled":1,"actions":"email"}"####,
    ),
    (
        "real time",
        r####"    status: STAGING
    query: index=main
    scheduling:
      type: Real Time
"####,
        r####"es
POST https://splunk.example.org:8089/servicesNS/nobody/search/saved/searches/ {"name":"Typed rule - Rule","search":"index=main","description":"A rule.\n\nopentide rule 00000000-0000-4000-8005-000000000902"}
POST https://splunk.example.org:8089/servicesNS/nobody/search/saved/searches/Typed%20rule%20-%20Rule {"search":"index=main","dispatch.earliest_time":"rt","dispatch.latest_time":"rt","cron_schedule":"* * * * *","alert.severity":5,"action.correlationsearch.enabled":"true","action.correlationsearch.label":"Typed rule - Rule","action.correlationsearch.annotations.mitre_attack":"T1059.001, T1003","alert.managedBy":"","alert.track":"default","description":"A rule.\n\nopentide rule 00000000-0000-4000-8005-000000000902","action.notable.param.rule_title":"Typed rule - Rule","action.notable.param.rule_description":"A rule.","action.notable.param.severity":"high"}
POST https://splunk.example.org:8089/servicesNS/nobody/search/saved/searches/Typed%20rule%20-%20Rule {"search":"index=main","is_scheduled":1,"actions":"notable"}
plain
POST https://splunk-plain.example.org:8089/servicesNS/nobody/search/saved/searches/ {"name":"Typed rule","search":"index=main","description":"A rule.\n\nopentide rule 00000000-0000-4000-8005-000000000902"}
POST https://splunk-plain.example.org:8089/servicesNS/nobody/search/saved/searches/Typed%20rule {"search":"index=main","dispatch.earliest_time":"rt","dispatch.latest_time":"rt","cron_schedule":"* * * * *","alert.severity":5,"alert.managedBy":"","alert.track":"default","description":"A rule.\n\nopentide rule 00000000-0000-4000-8005-000000000902"}
POST https://splunk-plain.example.org:8089/servicesNS/nobody/search/saved/searches/Typed%20rule {"search":"index=main","is_scheduled":1,"actions":""}"####,
    ),
    (
        "real time over a window, started by its schedule",
        r####"    status: STAGING
    query: index=main
    scheduling:
      type: Real Time
      schedule: {frequency: 5m}
      timerange: {lookback: 90m}
"####,
        r####"es
POST https://splunk.example.org:8089/servicesNS/nobody/search/saved/searches/ {"name":"Typed rule - Rule","search":"index=main","description":"A rule.\n\nopentide rule 00000000-0000-4000-8005-000000000902"}
POST https://splunk.example.org:8089/servicesNS/nobody/search/saved/searches/Typed%20rule%20-%20Rule {"search":"index=main","dispatch.earliest_time":"rt-90m","dispatch.latest_time":"rt-0m","cron_schedule":"*/5 * * * *","alert.severity":5,"action.correlationsearch.enabled":"true","action.correlationsearch.label":"Typed rule - Rule","action.correlationsearch.annotations.mitre_attack":"T1059.001, T1003","alert.managedBy":"","alert.track":"default","description":"A rule.\n\nopentide rule 00000000-0000-4000-8005-000000000902","action.notable.param.rule_title":"Typed rule - Rule","action.notable.param.rule_description":"A rule.","action.notable.param.severity":"high"}
POST https://splunk.example.org:8089/servicesNS/nobody/search/saved/searches/Typed%20rule%20-%20Rule {"search":"index=main","is_scheduled":1,"actions":"notable"}
plain
POST https://splunk-plain.example.org:8089/servicesNS/nobody/search/saved/searches/ {"name":"Typed rule","search":"index=main","description":"A rule.\n\nopentide rule 00000000-0000-4000-8005-000000000902"}
POST https://splunk-plain.example.org:8089/servicesNS/nobody/search/saved/searches/Typed%20rule {"search":"index=main","dispatch.earliest_time":"rt-90m","dispatch.latest_time":"rt-0m","cron_schedule":"*/5 * * * *","alert.severity":5,"alert.managedBy":"","alert.track":"default","description":"A rule.\n\nopentide rule 00000000-0000-4000-8005-000000000902"}
POST https://splunk-plain.example.org:8089/servicesNS/nobody/search/saved/searches/Typed%20rule {"search":"index=main","is_scheduled":1,"actions":""}"####,
    ),
    (
        "a schedule with no type",
        r####"    status: STAGING
    query: index=main
    scheduling:
      schedule: {frequency: 15m}
"####,
        r####"es
POST https://splunk.example.org:8089/servicesNS/nobody/search/saved/searches/ {"name":"Typed rule - Rule","search":"index=main","description":"A rule.\n\nopentide rule 00000000-0000-4000-8005-000000000902"}
POST https://splunk.example.org:8089/servicesNS/nobody/search/saved/searches/Typed%20rule%20-%20Rule {"search":"index=main","cron_schedule":"*/15 * * * *","alert.severity":5,"action.correlationsearch.enabled":"true","action.correlationsearch.label":"Typed rule - Rule","action.correlationsearch.annotations.mitre_attack":"T1059.001, T1003","alert.managedBy":"","alert.track":"default","description":"A rule.\n\nopentide rule 00000000-0000-4000-8005-000000000902","action.notable.param.rule_title":"Typed rule - Rule","action.notable.param.rule_description":"A rule.","action.notable.param.severity":"high"}
POST https://splunk.example.org:8089/servicesNS/nobody/search/saved/searches/Typed%20rule%20-%20Rule {"search":"index=main","is_scheduled":1,"actions":"notable"}
plain
POST https://splunk-plain.example.org:8089/servicesNS/nobody/search/saved/searches/ {"name":"Typed rule","search":"index=main","description":"A rule.\n\nopentide rule 00000000-0000-4000-8005-000000000902"}
POST https://splunk-plain.example.org:8089/servicesNS/nobody/search/saved/searches/Typed%20rule {"search":"index=main","cron_schedule":"*/15 * * * *","alert.severity":5,"alert.managedBy":"","alert.track":"default","description":"A rule.\n\nopentide rule 00000000-0000-4000-8005-000000000902"}
POST https://splunk-plain.example.org:8089/servicesNS/nobody/search/saved/searches/Typed%20rule {"search":"index=main","is_scheduled":1,"actions":""}"####,
    ),
    (
        "a schedule of nulls",
        r####"    status: STAGING
    query: index=main
    scheduling:
      schedule: {frequency: null}
"####,
        r####"es
POST https://splunk.example.org:8089/servicesNS/nobody/search/saved/searches/ {"name":"Typed rule - Rule","search":"index=main","description":"A rule.\n\nopentide rule 00000000-0000-4000-8005-000000000902"}
POST https://splunk.example.org:8089/servicesNS/nobody/search/saved/searches/Typed%20rule%20-%20Rule {"search":"index=main","alert.severity":5,"action.correlationsearch.enabled":"true","action.correlationsearch.label":"Typed rule - Rule","action.correlationsearch.annotations.mitre_attack":"T1059.001, T1003","alert.managedBy":"","alert.track":"default","description":"A rule.\n\nopentide rule 00000000-0000-4000-8005-000000000902","action.notable.param.rule_title":"Typed rule - Rule","action.notable.param.rule_description":"A rule.","action.notable.param.severity":"high"}
POST https://splunk.example.org:8089/servicesNS/nobody/search/saved/searches/Typed%20rule%20-%20Rule {"search":"index=main","is_scheduled":1,"actions":"notable"}
plain
POST https://splunk-plain.example.org:8089/servicesNS/nobody/search/saved/searches/ {"name":"Typed rule","search":"index=main","description":"A rule.\n\nopentide rule 00000000-0000-4000-8005-000000000902"}
POST https://splunk-plain.example.org:8089/servicesNS/nobody/search/saved/searches/Typed%20rule {"search":"index=main","alert.severity":5,"alert.managedBy":"","alert.track":"default","description":"A rule.\n\nopentide rule 00000000-0000-4000-8005-000000000902"}
POST https://splunk-plain.example.org:8089/servicesNS/nobody/search/saved/searches/Typed%20rule {"search":"index=main","is_scheduled":1,"actions":""}"####,
    ),
    (
        "an empty schedule",
        r####"    status: STAGING
    query: index=main
    scheduling:
      schedule: {}
"####,
        r####"es
POST https://splunk.example.org:8089/servicesNS/nobody/search/saved/searches/ {"name":"Typed rule - Rule","search":"index=main","description":"A rule.\n\nopentide rule 00000000-0000-4000-8005-000000000902"}
POST https://splunk.example.org:8089/servicesNS/nobody/search/saved/searches/Typed%20rule%20-%20Rule {"search":"index=main","alert.severity":5,"action.correlationsearch.enabled":"true","action.correlationsearch.label":"Typed rule - Rule","action.correlationsearch.annotations.mitre_attack":"T1059.001, T1003","alert.managedBy":"","alert.track":"default","description":"A rule.\n\nopentide rule 00000000-0000-4000-8005-000000000902","action.notable.param.rule_title":"Typed rule - Rule","action.notable.param.rule_description":"A rule.","action.notable.param.severity":"high"}
POST https://splunk.example.org:8089/servicesNS/nobody/search/saved/searches/Typed%20rule%20-%20Rule {"search":"index=main","actions":"notable"}
plain
POST https://splunk-plain.example.org:8089/servicesNS/nobody/search/saved/searches/ {"name":"Typed rule","search":"index=main","description":"A rule.\n\nopentide rule 00000000-0000-4000-8005-000000000902"}
POST https://splunk-plain.example.org:8089/servicesNS/nobody/search/saved/searches/Typed%20rule {"search":"index=main","alert.severity":5,"alert.managedBy":"","alert.track":"default","description":"A rule.\n\nopentide rule 00000000-0000-4000-8005-000000000902"}
POST https://splunk-plain.example.org:8089/servicesNS/nobody/search/saved/searches/Typed%20rule {"search":"index=main","actions":""}"####,
    ),
    (
        "an empty scheduling",
        r####"    status: STAGING
    query: index=main
    scheduling: {}
    trigger: {}
    actions: {}
"####,
        r####"es
POST https://splunk.example.org:8089/servicesNS/nobody/search/saved/searches/ {"name":"Typed rule - Rule","search":"index=main","description":"A rule.\n\nopentide rule 00000000-0000-4000-8005-000000000902"}
POST https://splunk.example.org:8089/servicesNS/nobody/search/saved/searches/Typed%20rule%20-%20Rule {"search":"index=main","alert.severity":5,"action.correlationsearch.enabled":"true","action.correlationsearch.label":"Typed rule - Rule","action.correlationsearch.annotations.mitre_attack":"T1059.001, T1003","alert.managedBy":"","alert.track":"default","description":"A rule.\n\nopentide rule 00000000-0000-4000-8005-000000000902","action.notable.param.rule_title":"Typed rule - Rule","action.notable.param.rule_description":"A rule.","action.notable.param.severity":"high"}
POST https://splunk.example.org:8089/servicesNS/nobody/search/saved/searches/Typed%20rule%20-%20Rule {"search":"index=main","actions":"notable"}
plain
POST https://splunk-plain.example.org:8089/servicesNS/nobody/search/saved/searches/ {"name":"Typed rule","search":"index=main","description":"A rule.\n\nopentide rule 00000000-0000-4000-8005-000000000902"}
POST https://splunk-plain.example.org:8089/servicesNS/nobody/search/saved/searches/Typed%20rule {"search":"index=main","alert.severity":5,"alert.managedBy":"","alert.track":"default","description":"A rule.\n\nopentide rule 00000000-0000-4000-8005-000000000902"}
POST https://splunk-plain.example.org:8089/servicesNS/nobody/search/saved/searches/Typed%20rule {"search":"index=main","actions":""}"####,
    ),
    (
        "a custom frequency",
        r####"    status: STAGING
    query: index=main
    scheduling:
      schedule: {frequency: 1d, custom_time: 03h30}
"####,
        r####"es
POST https://splunk.example.org:8089/servicesNS/nobody/search/saved/searches/ {"name":"Typed rule - Rule","search":"index=main","description":"A rule.\n\nopentide rule 00000000-0000-4000-8005-000000000902"}
POST https://splunk.example.org:8089/servicesNS/nobody/search/saved/searches/Typed%20rule%20-%20Rule {"search":"index=main","cron_schedule":"30 03 */1 * *","alert.severity":5,"action.correlationsearch.enabled":"true","action.correlationsearch.label":"Typed rule - Rule","action.correlationsearch.annotations.mitre_attack":"T1059.001, T1003","alert.managedBy":"","alert.track":"default","description":"A rule.\n\nopentide rule 00000000-0000-4000-8005-000000000902","action.notable.param.rule_title":"Typed rule - Rule","action.notable.param.rule_description":"A rule.","action.notable.param.severity":"high"}
POST https://splunk.example.org:8089/servicesNS/nobody/search/saved/searches/Typed%20rule%20-%20Rule {"search":"index=main","is_scheduled":1,"actions":"notable"}
plain
POST https://splunk-plain.example.org:8089/servicesNS/nobody/search/saved/searches/ {"name":"Typed rule","search":"index=main","description":"A rule.\n\nopentide rule 00000000-0000-4000-8005-000000000902"}
POST https://splunk-plain.example.org:8089/servicesNS/nobody/search/saved/searches/Typed%20rule {"search":"index=main","cron_schedule":"30 03 */1 * *","alert.severity":5,"alert.managedBy":"","alert.track":"default","description":"A rule.\n\nopentide rule 00000000-0000-4000-8005-000000000902"}
POST https://splunk-plain.example.org:8089/servicesNS/nobody/search/saved/searches/Typed%20rule {"search":"index=main","is_scheduled":1,"actions":""}"####,
    ),
    (
        "severity from the response",
        r####"    status: STAGING
    query: index=main
    trigger: {condition: number of events, comparator: less than, threshold: 0}
"####,
        r####"es
POST https://splunk.example.org:8089/servicesNS/nobody/search/saved/searches/ {"name":"Typed rule - Rule","search":"index=main","description":"A rule.\n\nopentide rule 00000000-0000-4000-8005-000000000902"}
POST https://splunk.example.org:8089/servicesNS/nobody/search/saved/searches/Typed%20rule%20-%20Rule {"search":"index=main","alert_type":"number of events","alert_comparator":"less than","alert_threshold":0,"alert.severity":5,"action.correlationsearch.enabled":"true","action.correlationsearch.label":"Typed rule - Rule","action.correlationsearch.annotations.mitre_attack":"T1059.001, T1003","alert.managedBy":"","alert.track":"default","description":"A rule.\n\nopentide rule 00000000-0000-4000-8005-000000000902","action.notable.param.rule_title":"Typed rule - Rule","action.notable.param.rule_description":"A rule.","action.notable.param.severity":"high"}
POST https://splunk.example.org:8089/servicesNS/nobody/search/saved/searches/Typed%20rule%20-%20Rule {"search":"index=main","actions":"notable"}
plain
POST https://splunk-plain.example.org:8089/servicesNS/nobody/search/saved/searches/ {"name":"Typed rule","search":"index=main","description":"A rule.\n\nopentide rule 00000000-0000-4000-8005-000000000902"}
POST https://splunk-plain.example.org:8089/servicesNS/nobody/search/saved/searches/Typed%20rule {"search":"index=main","alert_type":"number of events","alert_comparator":"less than","alert_threshold":0,"alert.severity":5,"alert.managedBy":"","alert.track":"default","description":"A rule.\n\nopentide rule 00000000-0000-4000-8005-000000000902"}
POST https://splunk-plain.example.org:8089/servicesNS/nobody/search/saved/searches/Typed%20rule {"search":"index=main","actions":""}"####,
    ),
    (
        "a disabled rule",
        r####"    status: DISABLED
    query: '  index=main  '
    advanced: {alert.managedBy: soc, description: mine}
"####,
        r####"es
POST https://splunk.example.org:8089/servicesNS/nobody/search/saved/searches/ {"name":"Typed rule - Rule","search":"index=main","description":"A rule.\n\nopentide rule 00000000-0000-4000-8005-000000000902"}
POST https://splunk.example.org:8089/servicesNS/nobody/search/saved/searches/Typed%20rule%20-%20Rule {"search":"index=main","alert.severity":5,"disabled":"true","action.correlationsearch.enabled":"true","action.correlationsearch.label":"Typed rule - Rule","action.correlationsearch.annotations.mitre_attack":"T1059.001, T1003","alert.managedBy":"soc","description":"A rule.\n\nopentide rule 00000000-0000-4000-8005-000000000902","alert.track":"default","action.notable.param.rule_title":"Typed rule - Rule","action.notable.param.rule_description":"A rule.","action.notable.param.severity":"high"}
POST https://splunk.example.org:8089/servicesNS/nobody/search/saved/searches/Typed%20rule%20-%20Rule {"search":"index=main","actions":"notable"}
plain
POST https://splunk-plain.example.org:8089/servicesNS/nobody/search/saved/searches/ {"name":"Typed rule","search":"index=main","description":"A rule.\n\nopentide rule 00000000-0000-4000-8005-000000000902"}
POST https://splunk-plain.example.org:8089/servicesNS/nobody/search/saved/searches/Typed%20rule {"search":"index=main","alert.severity":5,"disabled":"true","alert.managedBy":"soc","description":"A rule.\n\nopentide rule 00000000-0000-4000-8005-000000000902","alert.track":"default"}
POST https://splunk-plain.example.org:8089/servicesNS/nobody/search/saved/searches/Typed%20rule {"search":"index=main","actions":""}"####,
    ),
    (
        "a removed rule",
        r####"    status: REMOVED
    query: index=main
"####,
        r####"es
DELETE https://splunk.example.org:8089/servicesNS/nobody/search/saved/searches/Typed+rule+-+Rule null
plain
DELETE https://splunk-plain.example.org:8089/servicesNS/nobody/search/saved/searches/Typed+rule null"####,
    ),
    (
        "a removed rule names its own correlation setting, not the tenant's",
        r####"    status: REMOVED
    query: index=main
    correlation_search: false
"####,
        r####"es
DELETE https://splunk.example.org:8089/servicesNS/nobody/search/saved/searches/Typed+rule null
plain
DELETE https://splunk-plain.example.org:8089/servicesNS/nobody/search/saved/searches/Typed+rule null"####,
    ),
    (
        "a removed correlation search on a plain tenant",
        r####"    status: REMOVED
    query: index=main
    correlation_search: true
"####,
        r####"es
DELETE https://splunk.example.org:8089/servicesNS/nobody/search/saved/searches/Typed+rule+-+Rule null
plain
DELETE https://splunk-plain.example.org:8089/servicesNS/nobody/search/saved/searches/Typed+rule+-+Rule null"####,
    ),
    (
        "correlation off",
        r####"    status: STAGING
    query: index=main
    correlation_search: false
    actions:
      notable: {security_domain: Network}
"####,
        r####"es
POST https://splunk.example.org:8089/servicesNS/nobody/search/saved/searches/ {"name":"Typed rule","search":"index=main","description":"A rule.\n\nopentide rule 00000000-0000-4000-8005-000000000902"}
POST https://splunk.example.org:8089/servicesNS/nobody/search/saved/searches/Typed%20rule {"search":"index=main","alert.severity":5,"action.notable.param.security_domain":"network","alert.managedBy":"","alert.track":"default","description":"A rule.\n\nopentide rule 00000000-0000-4000-8005-000000000902","action.notable":1,"action.notable.param.rule_title":"Typed rule","action.notable.param.rule_description":"A rule.","action.notable.param.severity":"high"}
POST https://splunk.example.org:8089/servicesNS/nobody/search/saved/searches/Typed%20rule {"search":"index=main","actions":"notable"}
plain
POST https://splunk-plain.example.org:8089/servicesNS/nobody/search/saved/searches/ {"name":"Typed rule","search":"index=main","description":"A rule.\n\nopentide rule 00000000-0000-4000-8005-000000000902"}
POST https://splunk-plain.example.org:8089/servicesNS/nobody/search/saved/searches/Typed%20rule {"search":"index=main","alert.severity":5,"alert.managedBy":"","alert.track":"default","description":"A rule.\n\nopentide rule 00000000-0000-4000-8005-000000000902"}
POST https://splunk-plain.example.org:8089/servicesNS/nobody/search/saved/searches/Typed%20rule {"search":"index=main","actions":""}"####,
    ),
    (
        "nulls and empty strings",
        r####"    status: STAGING
    query: index=main
    scheduling: {type: '', expires: '', schedule: null, timerange: {lookback: null, earliest: '', latest: ''}}
    trigger: {condition: '', comparator: null, threshold: null, severity: null, type: '', throttling: {fields: [], duration: '', group_name: ''}}
    actions: {notable: null, risk: {risk_objects: [], threat_objects: [], message: ''}, email: {to: '', include: {}}}
    advanced: null
"####,
        r####"es
POST https://splunk.example.org:8089/servicesNS/nobody/search/saved/searches/ {"name":"Typed rule - Rule","search":"index=main","description":"A rule.\n\nopentide rule 00000000-0000-4000-8005-000000000902"}
POST https://splunk.example.org:8089/servicesNS/nobody/search/saved/searches/Typed%20rule%20-%20Rule {"search":"index=main","alert.severity":5,"action.correlationsearch.enabled":"true","action.correlationsearch.label":"Typed rule - Rule","action.correlationsearch.annotations.mitre_attack":"T1059.001, T1003","alert.managedBy":"","alert.track":"default","description":"A rule.\n\nopentide rule 00000000-0000-4000-8005-000000000902","action.notable.param.rule_title":"Typed rule - Rule","action.notable.param.rule_description":"A rule.","action.notable.param.severity":"high"}
POST https://splunk.example.org:8089/servicesNS/nobody/search/saved/searches/Typed%20rule%20-%20Rule {"search":"index=main","actions":"notable"}
plain
POST https://splunk-plain.example.org:8089/servicesNS/nobody/search/saved/searches/ {"name":"Typed rule","search":"index=main","description":"A rule.\n\nopentide rule 00000000-0000-4000-8005-000000000902"}
POST https://splunk-plain.example.org:8089/servicesNS/nobody/search/saved/searches/Typed%20rule {"search":"index=main","alert.severity":5,"alert.managedBy":"","alert.track":"default","description":"A rule.\n\nopentide rule 00000000-0000-4000-8005-000000000902"}
POST https://splunk-plain.example.org:8089/servicesNS/nobody/search/saved/searches/Typed%20rule {"search":"index=main","actions":""}"####,
    ),
    (
        "flags",
        r####"    status: STAGING
    query: index=main
    flags: [one, two]
"####,
        r####"es
POST https://splunk.example.org:8089/servicesNS/nobody/search/saved/searches/ {"name":"Typed rule - Rule","search":"index=main","description":"A rule.\n\nopentide rule 00000000-0000-4000-8005-000000000902"}
POST https://splunk.example.org:8089/servicesNS/nobody/search/saved/searches/Typed%20rule%20-%20Rule {"search":"index=main","alert.severity":5,"action.correlationsearch.enabled":"true","action.correlationsearch.label":"Typed rule - Rule","action.correlationsearch.annotations.mitre_attack":"T1059.001, T1003","alert.managedBy":"","alert.track":"default","description":"A rule.\n\nopentide rule 00000000-0000-4000-8005-000000000902","action.notable.param.rule_title":"Typed rule - Rule","action.notable.param.rule_description":"A rule.","action.notable.param.severity":"high"}
POST https://splunk.example.org:8089/servicesNS/nobody/search/saved/searches/Typed%20rule%20-%20Rule {"search":"index=main","actions":"notable"}
plain
POST https://splunk-plain.example.org:8089/servicesNS/nobody/search/saved/searches/ {"name":"Typed rule","search":"index=main","description":"A rule.\n\nopentide rule 00000000-0000-4000-8005-000000000902"}
POST https://splunk-plain.example.org:8089/servicesNS/nobody/search/saved/searches/Typed%20rule {"search":"index=main","alert.severity":5,"alert.managedBy":"","alert.track":"default","description":"A rule.\n\nopentide rule 00000000-0000-4000-8005-000000000902"}
POST https://splunk-plain.example.org:8089/servicesNS/nobody/search/saved/searches/Typed%20rule {"search":"index=main","actions":""}"####,
    ),
];
