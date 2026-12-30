"""Scratch measurement (#5244, T5b and T5c): what the commands over groups and joins give.

Never merged: it runs on the scratch branch measure/spl-t5b through oracle.yml's Splunk
job. It waits for splunkd, indexes twelve events, and prints one `MEASURE {json}` line
per search: the search, every field of every result in order, and the errors.
"""
import base64
import json
import os
import ssl
import sys
import time
import urllib.error
import urllib.parse
import urllib.request

URL = os.environ.get("SPLUNK_URL", "https://127.0.0.1:8089")
PASSWORD = os.environ["SPLUNK_PASSWORD"]
CTX = ssl.create_default_context()
CTX.check_hostname = False
CTX.verify_mode = ssl.CERT_NONE
AUTH = "Basic " + base64.b64encode(f"admin:{PASSWORD}".encode()).decode()


def request(path, data=None, query=None):
    url = URL + path + ("?" + urllib.parse.urlencode(query) if query else "")
    body = data if isinstance(data, bytes) or data is None else urllib.parse.urlencode(data).encode()
    req = urllib.request.Request(url, data=body, headers={"Authorization": AUTH})
    with urllib.request.urlopen(req, context=CTX, timeout=600) as r:
        return r.read()


def wait():
    for _ in range(240):
        try:
            request("/services/server/info", query={"output_mode": "json"})
            return
        except Exception:
            time.sleep(5)
    sys.exit("splunkd never answered")


def search(text):
    try:
        raw = request(
            "/services/search/jobs/export",
            {"search": text, "output_mode": "json", "earliest_time": "0", "latest_time": "+10y"},
        )
    except urllib.error.HTTPError as e:
        return [], ["HTTP %s: %s" % (e.code, e.read().decode(errors="replace")[:500])]
    rows, errors = [], []
    for line in raw.decode().splitlines():
        if not line.strip():
            continue
        item = json.loads(line)
        if "result" in item:
            rows.append(item["result"])
        for m in item.get("messages", []) or []:
            if m.get("type") in ("FATAL", "ERROR", "WARN"):
                errors.append(m.get("type") + ": " + str(m.get("text")))
    return rows, errors


# Twelve events, id 1 the oldest; each a second apart.
EVENTS = [
    'id=1 h=web1 u=Admin v="10 a" n=3 st=404 p="cmd.exe"',
    'id=2 h=web1 u=bob v="5 a" n=10 st=200 p="a,b"',
    'id=3 h=db1 v="9:30" n=2.5 st=ok',
    'id=4 h=db1 u="" v=7 st=500 p="EXE"',
    'id=5 h=web2 u=10 v=10 n=9 st=200',
    'id=6 h=db1 u=010 v=-3 n=x st=404',
    'id=7 h=web1 u=bob v=+5 n=10 st=500',
    'id=8 h=web2 u=Bob v="," n=-4 st=200',
    'id=9 h=web2 u=BOB v=a n=1e1 st=200',
    'id=10 h=db1 u=bob v=1.5 n=" 7" st=ok',
    'id=11 h=web1 v=010 n=0x1A st=404',
    'id=12 h=web2 u=x v="" n=010 st=500',
]

B = "search index=main sourcetype=spl_t5a"
MK = "| makeresults"
Q = []


def q(name, text):
    Q.append((name, text))


def rows_of(values, name="v"):
    joined = "|".join(values)
    return (
        f'{MK} | eval {name}=split("{joined}", "|") | mvexpand {name} '
        f'| streamstats count as i | eval {name}=if({name}="NULL", null(), {name})'
    )


V = ["10", "9", "010", "10.0", "1e1", "bob", "", "NULL", " 7", "0x1A", "+4", "-3"]
W = ["010", "9", "bob"]
NUMS = ["1", "10"]

# ---- the functions of stats
for v, label in ((V, "V"), (["bob", "Admin", "", "a"], "T"), (["010"], "O"), (["1e1", "2"], "E"),
                 (["10.0", "2"], "P"), (["", "5"], "M"), ([""], "Z"), (["1", "2", "2.50"], "D"),
                 (["100000000000000000000", "1"], "BIG"), (["0.1", "0.2"], "F"), (["-1", "-2"], "N"),
                 (["1", "1", "2", "4"], "S"), (["Infinity", "1"], "I"), (["nan", "1"], "NAN")):
    for f in ("sum", "avg", "min", "max", "range", "stdev", "stdevp", "var", "varp", "sumsq", "median",
              "perc50", "perc90", "exactperc50", "first", "last", "values", "list", "count", "dc", "mode"):
        pass
    fs = ("sum", "avg", "min", "max", "range", "stdev", "stdevp", "var", "varp", "sumsq", "median",
          "perc50", "perc90", "exactperc50", "first", "last", "values", "list", "count", "dc", "estdc", "mode")
    q("agg " + label, f"{rows_of(v)} | stats " + " ".join(f"{f}(v) as x_{f}" for f in fs))
q("agg names", f"{B} | stats count, c, count(u), c(u), dc(u), distinct_count(u), sum(n), p50(n), perc50(n), P90(n), Sum(st), COUNT(h), median(n), values(u), earliest(u), earliest_time(u)")
q("agg names 2", f"{B} | stats Count, avg(\"n\"), max('n'), min(_time), first(id), estdc(u)")
q("agg count()", f"{B} | stats count()")
q("agg count(*)", f"{B} | stats count(*)")
q("agg count as h by h", f"{B} | stats count as h by h")
q("agg by twice", f"{B} | stats count by h h")
q("agg same alias", f"{B} | stats count as x, sum(id) as x")
q("agg same alias turned", f"{B} | stats sum(id) as x, count as x")
q("agg alias of a default", f"{B} | stats sum(id) as count, count")
for a, b in (("count(u)", "c(u)"), ("count", "c"), ("dc(u)", "distinct_count(u)"), ("dc(u)", "estdc(u)"), ("perc50(id)", "p50(id)"),
             ("perc50(id)", "median(id)"), ("exactperc50(id)", "perc50(id)"), ("avg(id)", "mean(id)"), ("avg(id)", "avg(\"id\")"),
             ("sum(id)", "SUM(id)"), ("stdev(id)", "stdevp(id)"), ("perc50(id)", "perc50.0(id)"), ("perc5(id)", "perc05(id)"),
             ("min(_time)", "earliest_time(id)"), ("count(eval(id>3))", "count(eval(id>3))"), ("count(eval(id>3))", "count(eval(id > 3))"),
             ("count(eval(id>3))", "c(eval(id>3))"), ("first(id)", "earliest(id)"), ("values(u)", "values(u)")):
    q(f"same: {a} {b}", f"{B} | stats {a} as a, {b} as b")
q("same: with and without a name", f"{B} | stats avg(id), avg(id) as b")
q("same: without and with a name", f"{B} | stats avg(id) as b, avg(id)")
q("same: mean avg names", f"{B} | stats mean(id), avg(id)")
q("same: eventstats", f"{B} id<3 | eventstats avg(id) as a, mean(id) as b | table a b")
q("same: streamstats", f"{B} id<3 | streamstats avg(id) as a, mean(id) as b | table a b")
q("same: chart", f"{B} | chart avg(id) as a, mean(id) as b by h")
q("same: by other text", f"{B} | stats count(eval(h=\"web1\")) as a, count(eval(h=\"db1\")) as b, sum(id) as c, sum(n) as d")

# ---- eval in an aggregate
for e in ("count(eval(n))", "count(eval(n>5)) as x", "count(eval(n>5))", "sum(eval(id*2)) as x", "sum(eval(id*2))",
          "count(eval(id*2)) as x", "count(eval(\"a\")) as x", "count(eval(null())) as x", "dc(eval(lower(u))) as x",
          "values(eval(upper(u))) as x", "avg(eval(if(st=\"200\",1,0))) as x", "sum(eval(st=\"200\")) as x", "sum(eval(if(st=\"200\",1,null()))) as x",
          "count(eval(if(st=\"200\",1,null()))) as x", "count(eval(split(h,\"e\"))) as x", "sum(eval(\"5\")) as x", "max(eval(\"5\")) as x",
          "first(eval(id+1)) as x", "count(eval(id=1 OR id=2)) as x", "count(if(id>3,1,null())) as x", "count(eval(isnull(u))) as x",
          "values(eval(id.\"x\")) as x", "min(eval(id/4)) as x", "count(lower(u)) as x", "earliest(eval(u)) as x", "dc(eval(st=\"200\")) as x",
          "count(eval(nosuch=\"1\")) as x", "count(eval(st)) as x"):
    q("eval in: " + e, f"{B} | stats {e}")
    if "as x" in e:
        q("eval in by: " + e, f"{B} | stats {e} by h")
q("eval in: eventstats", f"{B} id<4 | eventstats count(eval(n>2)) as x | table id x")
q("eval in: streamstats", f"{B} id<4 | sort 0 id | streamstats count(eval(n>2)) as x | table id x")

# ---- groups
q("empty: count", f"{B} h=none | stats count")
q("empty: count(u)", f"{B} h=none | stats count(u) as a")
q("empty: count eval", f"{B} h=none | stats count(eval(n>1)) as a")
q("empty: dc", f"{B} h=none | stats dc(u) as a")
q("empty: estdc", f"{B} h=none | stats estdc(u) as a")
q("empty: count sum", f"{B} h=none | stats count sum(n) as s")
q("empty: values", f"{B} h=none | stats values(n) as s")
q("empty: list", f"{B} h=none | stats list(n) as s")
q("empty: by", f"{B} h=none | stats count by h")
q("empty: eventstats", f"{B} h=none | eventstats count")
q("empty: chart", f"{B} h=none | chart count")
q("empty: chart over", f"{B} h=none | chart count over h")
q("empty: tstats", "| tstats count where index=main sourcetype=nosuch")
q("empty: tstats by", "| tstats count where index=main sourcetype=nosuch by host")
q("empty: tstats min", "| tstats min(_time) as a where index=main sourcetype=nosuch")
q("empty: top", f"{B} h=none | top h")
q("first: stats count", "| stats count")
q("first: eventstats count", "| eventstats count")
q("first: chart count", "| chart count")
q("first: top", "| top a")
q("first: bin", "| bin _time span=1h")
q("nothing read: sum", f"{B} | stats sum(nosuch) as s | eval k=1 | table s k")
q("nothing read: sum texts", f"{B} | stats sum(h) as s | eval k=1 | table s k")
q("nothing read: values", f"{B} | stats values(nosuch) as s | eval k=1 | table s k")
q("nothing read: dc", f"{B} | stats dc(nosuch) as s | eval k=1 | table s k")
q("nothing read: count", f"{B} | stats count(nosuch) as s | eval k=1 | table s k")
q("nothing read: count sum", f"{B} | stats count(nosuch) as s sum(nosuch) as t | eval k=1 | table s t k")
q("nothing read: sum by", f"{B} | stats sum(nosuch) as s by h | eval k=1 | table h s k")
q("nothing read: values by", f"{B} | stats values(nosuch) as s by h | eval k=if(isnull(s),\"null\",\"not\") | table h s k")
q("nothing read: values isnull", f"{B} | stats values(nosuch) as s count | eval k=if(isnull(s),\"null\",\"not\"), c=mvcount(s) | table s k c")
q("nothing read: list isnull", f"{B} | stats list(nosuch) as s count | eval k=if(isnull(s),\"null\",\"not\") | table s k")
L = (f"{MK} count=5 | streamstats count as i | eval l=case(i=1,split(\"b,a,b\",\",\"),i=2,split(\"a,c\",\",\"),i=3,\"10\",i=4,split(\"5,10\",\",\")), "
     "m=case(i=1,\"x\",i=2,split(\"x,y\",\",\"),i=4,\"\"), n=i ")
q("list: base", f"{L}| table i l m n")
q("list: by two", f"{L}| stats count sum(n) as s list(i) as is by l m")
q("list: by", f"{L}| stats count list(i) as is values(m) as ms by l")
q("list: aggregates", f"{L}| stats count(l) as a, dc(l) as b, values(l) as c, list(l) as d, first(l) as e, last(l) as f, min(l) as g, max(l) as h, sum(l) as j, earliest(l) as k, latest(l) as m")
q("list: dedup_splitvals", f"{L}| stats dedup_splitvals=t count sum(n) as s by l")
q("list: eventstats by", f"{L}| eventstats count list(i) as is by l | table i l count is")
q("list: streamstats by", f"{L}| streamstats count by l | table i l count")
q("list: chart", f"{L}| chart count by l")
q("list: top", f"{L}| top l")
q("list: top 2", f"{L}| top l m")
q("list: top by", f"{L}| top l by m")
X = f"{MK} count=3 | streamstats count as i | eval a=if(i<3,\"\",\"z\") | makemv delim=\",\" a "
q("no value: by", f"{X}| stats count by a")
q("no value: aggregates", f"{X}| where i<3 | stats count(a) as c dc(a) as d values(a) as e list(a) as f first(a) as g sum(a) as h count")
q("no value: first", f"{X}| stats first(a) as g last(a) as h")
q("no value: eventstats", f"{X}| eventstats count as c by a | table i c")
q("no value: streamstats", f"{X}| streamstats count as c by a | table i c")
q("no value: top", f"{X}| top a")
q("order: keys", f"{rows_of(['b', 'B', 'a', '', '10', '9', '_', 'é', 'z', '-1'])} | stats count by v")
q("order: two keys", f"{B} | stats count by h st")
q("order: two keys turned", f"{B} | stats count by st h")
q("order: a key that begins another", f"{MK} count=4 | streamstats count as i | eval a=case(i=1,\"a\",i=2,\"ab\",i=3,\"a\",i=4,\"a b\"), b=case(i=1,\"z\",i=2,\"a\",i=3,\"b\",i=4,\"a\") | stats count by a b")
q("order: made numbers", f"{MK} count=12 | streamstats count as i | stats count by i")
q("order: chart", f"{MK} count=12 | streamstats count as i | chart count by i")
q("order: chart texts", f"{rows_of(['b', 'B', 'a', '', '10', '9', '_', '-1'])} | chart count by v")
q("order: eventstats", f"{B} | eventstats count by h | table id h count")
q("order: eventstats after sort", f"{B} | sort 0 u | eventstats count by h | table id h u count")
q("order: values", f"{rows_of(['b', 'B', 'a', '', '10', '9', 'é', 'z', '-1', '2'])} | stats values(v) as x")
q("order: values numbers", f"{MK} count=12 | streamstats count as i | stats values(i) as x list(i) as y first(i) as f last(i) as l")
q("list: 101", f"{MK} count=120 | streamstats count as i | stats list(i) as x | eval c=mvcount(x), l=mvindex(x,-1) | table c l")
q("list: values 120", f"{MK} count=120 | streamstats count as i | stats values(i) as x | eval c=mvcount(x) | table c")
q("list: eventstats 120", f"{MK} count=120 | streamstats count as i | eventstats list(i) as x | eval c=mvcount(x) | head 1 | table c")
q("list: streamstats 120", f"{MK} count=120 | streamstats count as i | streamstats list(i) as x | eval c=mvcount(x), l=mvindex(x,-1) | tail 1 | table c l")
q("stats: allnum=t", f"{B} | stats allnum=t sum(n) as a, sum(id) as b, count(n) as c, avg(n) as d, max(n) as e, values(n) as f")
q("stats: allnum=true", f"{B} | stats allnum=true sum(n) as a, sum(id) as b")
q("stats: allnum=t by", f"{B} | stats allnum=t sum(n) as a, max(n) as e by h")
q("eventstats: allnum=t", f"{B} id<8 | eventstats allnum=t sum(n) as a, sum(id) as b | table id a b")
q("streamstats: allnum=t", f"{B} id<8 | sort 0 id | streamstats allnum=t sum(n) as a, sum(id) as b | table id n a b")
q("stats: partitions", f"{B} | stats partitions=2 count by h")
q("stats: delim", f"{B} | stats delim=\":\" values(h) as x")
q("stats: an unknown option", f"{B} | stats foo=1 count")
q("stats: options behind", f"{B} | stats count by h allnum=t")
q("stats: where", f"{B} | stats count by h where count>3")
q("stats: a wildcard", f"{B} | stats sum(i*) as *")
q("stats: values(*) as *", f"{B} id<4 | table id h u | stats values(*) as * by h")
q("stats: without parentheses", f"{B} | table id n | stats sum")
q("stats: nothing", f"{B} | stats")
q("stats: by alone", f"{B} | stats by h")
q("stats: by _time", f"{B} id<3 | stats count by _time | eval t=typeof(_time) | table count t")
q("stats: _time after", f"{B} id<3 | stats count | eval t=if(isnull(_time),\"gone\",\"there\"), r=if(isnull(_raw),\"gone\",\"there\") | table t r")
q("stats: by a field without quotes", f"{B} | eval \"a b\"=h | stats count by \"a b\"")
q("stats: the time functions", f"{B} | eval b=_time | stats earliest(_time) as a latest(_time) as b2 min(_time) as c earliest_time(id) as d first(_time) as e avg(_time) as f sum(_time) as g range(_time) as h dc(_time) as i values(_time) as j min(b) as k | eval a=typeof(a).a, d1=d-c, e1=e-c, f1=f-c, k1=k-c | table a c d d1 e1 f1 k1 h i j")
q("stats: earliest without _time", f"{MK} count=3 | streamstats count as i | fields - _time | stats earliest(i) as a latest(i) as b first(i) as c earliest_time(i) as d")
q("stats: earliest of ties", f"{MK} count=3 | streamstats count as i | stats earliest(i) as a latest(i) as b first(i) as c last(i) as d")
q("stats: earliest, own time", f"{MK} count=4 | streamstats count as i | eval _time=case(i=1,5,i=2,3,i=3,9) | stats earliest(i) as a latest(i) as b earliest_time(i) as c latest_time(i) as d")
q("stats: earliest, time as text", f"{MK} count=4 | streamstats count as i | eval _time=case(i=1,\"5\",i=2,\"abc\",i=3,\"10\") | stats earliest(i) as a latest(i) as b")
q("stats: earliest of rows without the field", f"{B} | stats earliest(p) as a latest(p) as b first(p) as c last(p) as d")
q("stats: events first last", f"{B} | stats first(id) as a last(id) as b list(id) as c")
q("stats: earliest event ties", f"{B} | eval _time=100 | stats earliest(id) as a latest(id) as b first(id) as c last(id) as d")

# ---- percentiles
P = rows_of(["1", "2", "3", "4", "10"])
for p in ("0", "100", "99.9", "33", "50", "25", "101", "2.5", "-1", "050", "66.67"):
    q("perc " + p, f"{P} | stats perc{p}(v) as a exactperc{p}(v) as b p{p}(v) as c")
q("perc: by position", f"{MK} count=12 | streamstats count as i | stats perc90(i) as a exactperc90(i) as b exactperc99(i) as c exactperc100(i) as d exactperc0(i) as e exactperc5(i) as f median(i) as g perc75(i) as h")
q("perc: whole numbers", f"{rows_of(['1','2'])} | stats perc50(v) as a median(v) as b exactperc50(v) as c perc25(v) as d")
q("perc: decimals", f"{rows_of(['1.0','2'])} | stats perc50(v) as a median(v) as b exactperc50(v) as c")
q("perc: decimals 2", f"{rows_of(['1.5','2'])} | stats perc50(v) as a median(v) as b exactperc50(v) as c")
q("perc: of computed", f"{MK} count=2 | streamstats count as i | eval v=i/1 | stats median(v) as b perc50(v) as c")
q("perc: of computed halves", f"{MK} count=2 | streamstats count as i | eval v=i/2 | stats median(v) as b perc50(v) as c")
q("perc: median negative", f"{rows_of(['-1','-2'])} | stats median(v) as b perc50(v) as c")
q("perc: median negative 2", f"{rows_of(['-3','-2','-7','-10'])} | stats median(v) as b perc50(v) as c")
q("perc: upperperc", f"{P} | stats upperperc50(v) as a")
q("perc: no number", f"{P} | stats perc(v) as a")
q("perc: eventstats", f"{P} | eventstats perc50(v) as a median(v) as b | table i a b")
q("perc: streamstats", f"{P} | streamstats perc50(v) as a median(v) as b exactperc50(v) as c mode(v) as m | table i a b c m")
q("perc: 3000", f"{MK} count=3000 | streamstats count as i | stats perc50(i) as a perc90(i) as b exactperc50(i) as c median(i) as d")
q("stats: rate", f"{B} | stats rate(id) as a rate_avg(id) as b per_hour(id) as c estdc_error(id) as d")
q("stats: sparkline", f"{B} | stats sparkline(count) as a")

# ---- chart
q("chart: over by", f"{B} | chart count over h by st")
q("chart: by two", f"{B} | chart count by h st")
q("chart: by three", f"{B} | chart count by h st u")
q("chart: over two", f"{B} | chart count over h st")
q("chart: nothing", f"{B} | chart count")
q("chart: missing", f"{B} | chart count by u")
q("chart: two aggregates", f"{B} | chart count sum(id) as s by h")
q("chart: limit", f"{B} | chart limit=1 count by h")
q("chart: agg", f"{B} | chart agg=max count by h")
q("chart: cont", f"{B} | chart cont=f count by h")
q("chart: usenull", f"{B} | chart usenull=t count by u")
q("chart: over numbers", f"{MK} count=3 | streamstats count as i | eval k=i*5 | chart count over k")
q("chart: _time", f"{B} id<4 | chart count over _time")
q("chart: over h, sum texts", f"{B} | chart sum(u) as s over h")
q("chart: values", f"{B} | chart values(st) as s over h")
q("chart: 1000 rows", f"{MK} count=1500 | streamstats count as i | chart count over i | stats count")

# ---- eventstats
q("eventstats: over a field", f"{B} id<5 | eval c=\"old\" | eventstats count as c by u | table id u c")
q("eventstats: over a field, no value", f"{B} id<5 | eval c=\"old\" | eventstats sum(h) as c by h | table id h c")
q("eventstats: over the key", f"{B} id<5 | eventstats count as h by h | table id h")
q("eventstats: two keys", f"{B} | eventstats count as c by h u | table id h u c")
q("eventstats: _indextime", f"{B} id<3 | eventstats count | eval t=if(isnull(_indextime),\"gone\",\"there\") | table id t")
q("eventstats: values", f"{B} id<5 | eventstats values(u) as v first(id) as f last(id) as l dc(h) as d by h | table id v f l d")
q("eventstats: _time", f"{B} id<3 | eventstats max(_time) as _time | eval t=_time | stats dc(t) as d")
q("eventstats: count over nothing", f"{B} id<3 | eventstats count(nosuch) as a sum(nosuch) as b dc(nosuch) as c | eval k=if(isnull(b),\"null\",\"not\") | table id a b c k")
q("eventstats: by missing field", f"{B} id<3 | eventstats count as c by nosuch | table id c")

# ---- streamstats
S = f"{B} | sort 0 id | "
for c in ("streamstats count", "streamstats current=f count", "streamstats current=f sum(id) as x", "streamstats current=f dc(h) as x values(h) as y list(id) as z",
          "streamstats current=f window=2 sum(id) as x count as y", "streamstats window=2 count as x list(id) as y", "streamstats window=0 sum(id) as x",
          "streamstats window=1 sum(id) as x", "streamstats window=2 sum(id) as x by h", "streamstats window=2 global=t sum(id) as x by h", "streamstats window=2 global=f sum(id) as x by h",
          "streamstats global=f sum(id) as x by h", "streamstats count as x by u", "streamstats count as x by h u", "streamstats sum(n) as x", "streamstats sum(h) as x",
          "streamstats max(n) as x min(n) as y avg(n) as z", "streamstats window=2 max(n) as x min(n) as y", "streamstats dc(h) as x values(h) as y", "streamstats first(id) as x last(id) as y",
          "streamstats window=2 first(id) as x last(id) as y earliest(id) as z latest(id) as w", "streamstats current=f last(u) as x", "streamstats current=f window=1 last(u) as x", "streamstats current=f window=1 values(u) as x by h",
          "streamstats current=f window=1 global=f last(id) as x by h", "streamstats stdev(id) as x var(id) as y range(id) as z",
          "streamstats time_window=2s count", "streamstats reset_on_change=t count by h", "streamstats current=x count", "streamstats window=-1 count", "streamstats window=2.5 count", "streamstats earliest_time(id) as x"):
    q(c, f"{S}{c} | table id h u n count x y z w")
q("streamstats: over a field", f"{S}eval x=\"old\" | streamstats count as x by u | table id u x")
q("streamstats: over a field, no value", f"{S}eval x=\"old\" | streamstats sum(h) as x | table id x")
q("streamstats: over a field, current=f", f"{S}eval x=\"old\" | streamstats current=f sum(id) as x | table id x")
q("streamstats: over what it reads", f"{S}streamstats sum(id) as id | table id")
q("streamstats: over the key", f"{S}streamstats count as h by h | table id h")
q("streamstats: big window", f"{MK} count=10 | streamstats count as i | streamstats window=20000 sum(i) as s | tail 1 | table s")
q("streamstats: the order of events", f"{B} | streamstats count as c | table id c")

# ---- top and rare
T = rows_of(["b", "a", "c", "a", "d", "B", "10", "9", "e", "f", "g", "h", "NULL", ""])
for c in ("top v", "top 3 v", "top limit=3 v", "top limit=0 v", "top 0 v", "rare v", "rare 3 v", "rare limit=0 v", "rare limit=0 v showperc=f",
          "top 2 v limit=3", "top limit=3 useother=t v", "top limit=20 useother=t v", "top limit=3 useother=t otherstr=o v", "top v countfield=v", "top v countfield=a percentfield=a",
          "top 3 v showcount=f showperc=f", "top -1 v", "top limit=x v", "top", "top v,i limit=2", "top v i limit=2", "top 1", "top v*", "top \"v\" limit=1", "top limit=3 v by nosuch"):
    q(c, f"{T} | {c}")
q("top: ties in a group", f"{B} | top st by h")
q("top: ties in a group, limit 1", f"{B} | top 1 st by h")
q("rare: ties in a group", f"{B} | rare st by h")
q("rare: ties in a group, limit 1", f"{B} | rare 1 st by h")
q("top: two fields", f"{B} | top h st")
q("top: two fields 2", f"{B} | top st h")
q("rare: two fields", f"{B} | rare h st")
q("top: missing in a group", f"{B} | top u by h")
q("top: by a missing", f"{B} | top h by u")
q("top: by two", f"{B} | top limit=1 st by h u")
q("top: a field named count", f"{B} | eval count=h | top count")
q("top: a field named count, showcount=f", f"{B} | eval count=h | top count showcount=f")
q("top: a field named percent", f"{B} | eval percent=h | top percent")
q("top: 1 of 512", f"{MK} count=512 | streamstats count as i | eval k=if(i=1,\"a\",\"b\") | top k")
q("top: 3 of 512", f"{MK} count=512 | streamstats count as i | eval k=if(i<4,\"a\",\"b\") | top k")
q("top: 1 of 1536", f"{MK} count=1536 | streamstats count as i | eval k=if(i=1,\"a\",\"b\") | top k")
q("top: numbers tied", f"{MK} count=12 | streamstats count as i | top limit=0 i")
q("rare: numbers tied", f"{MK} count=12 | streamstats count as i | rare limit=0 i")
q("top: percent typeof", f"{B} | top 1 h | eval t=typeof(percent), u=typeof(count), p=percent.\"\" | table t u p")
q("top: _time after", f"{B} | top h | eval t=if(isnull(_time),\"gone\",\"there\") | table h t")

# ---- tstats
TS = "| tstats {} where index=main sourcetype=spl_t5a {}"
for a, b in (("count", ""), ("count", "by _time"), ("count", "by _time span=1s"), ("count", "by _time span=2s"), ("count", "by _time, sourcetype span=1h"), ("count", "by sourcetype _time span=1h"),
             ("count as c min(_time) as f max(_time) as g", "by host"), ("count(host) as c", ""), ("dc(host) as c values(host) as d", ""), ("count(nosuch) as c", ""), ("count", "by nosuch"), ("fillnull_value=x count", "by nosuch"),
             ("fillnull_value=x count", "by nosuch host"), ("fillnull_value=\"\" count", "by nosuch"), ("earliest(_time) as a latest(_time) as b", ""), ("first(host) as a last(host) as b", ""), ("avg(_time) as a", ""), ("sum(_time) as a", ""),
             ("range(_time) as a", ""), ("prestats=t count", ""), ("append=t count", ""), ("summariesonly=t count", ""), ("summariesonly=f allow_old_summaries=t local=f include_reduced_buckets=f chunk_size=1000 count", ""),
             ("count(eval(host=\"a\")) as x", ""), ("count avg(_time) as a mean(_time) as b", ""), ("list(host) as a", ""), ("stdev(_time) as a", ""), ("perc50(_time) as a median(_time) as b", ""), ("mode(host) as a", ""),
             ("latest(host) as a earliest(host) as b", ""), ("earliest_time(host) as a", ""), ("count as c", "by host host"), ("", "by host"), ("count", "host=* by source"), ("count count as b", ""), ("count(host) c(host) as b", "")):
    q(f"tstats {a} / {b}", TS.format(a, b))
q("tstats: no where", "| tstats count by index")
q("tstats: span before by", "| tstats count where index=main sourcetype=spl_t5a by _time host span=1d")
q("tstats: span month", "| tstats count where index=main sourcetype=spl_t5a by _time span=1mon")
q("tstats: span week", "| tstats count where index=main sourcetype=spl_t5a by _time span=1w")
q("tstats: later", f"{B} | tstats count where index=main")
q("tstats: a model", "| tstats count from datamodel=Endpoint.Processes")
q("tstats: a model of its own", "| tstats summariesonly=f count from datamodel=internal_audit_logs")
q("tstats: a word", "| tstats count where index=main sourcetype=spl_t5a web1")
q("tstats: OR", "| tstats count where index=main (sourcetype=spl_t5a OR sourcetype=x) NOT source=y")

# ---- bin
BN = rows_of(["3", "10", "2.5", "-4", "x", "", "NULL", "0", "5", "-5", "10.0", "1e1", "010", " 7", "12.75"])
for c in ("bin v span=5", "bin v span=0.5", "bin v span=2.5", "bin v span=1", "bin v span=0", "bin v span=-5", "bin span=5 v as w", "bin v as w span=5", "bin v", "bin v bins=3",
          "bin v span=5m", "bin v span=1h", "bin v span=2log10", "bin v span=log2", "bin v span=1000000", "bin v span=0.1", "bin v span=5.0", "bin v span=05", "bin v span=\"5\"", "bin v span=5 as w", "bin v i span=5", "bin", "bin span=5", "bin v span=.5", "bin v span=1e1",
          "bucket v span=5", "discretize v span=5", "bin nosuch span=5", "bin v span=5 minspan=1", "bin v span=3 bins=2"):
    q(c, f"{BN} | {c} | table i v w")
q("bin: a list", f"{MK} | eval v=split(\"3,12\",\",\") | bin v span=5 | table v")
q("bin: a list of time", f"{MK} | eval v=split(\"3700,12\",\",\") | bin v span=1h | table v")
q("bin: big", f"{rows_of(['1000000','1234567.5','99999999999'])} | bin v span=1000 | table i v")
TB = f"{MK} count=6 | streamstats count as i | eval _time=case(i=1,1767225600,i=2,1767229199.5,i=3,1767232799,i=4,1767311999,i=5,1772323200,i=6,-10), o=_time "
for c in ("span=1h", "span=60m", "span=5m", "span=5min", "span=5mins", "span=5minute", "span=5minutes", "span=30s", "span=30sec", "span=30secs", "span=30second", "span=30seconds", "span=2hr", "span=2hrs", "span=2hour", "span=2hours",
          "span=1d", "span=1day", "span=1days", "span=2d", "span=3d", "span=7d", "span=1w", "span=1mon", "span=1month", "span=1q", "span=1y", "span=3600", "span=100", "span=0.5", "span=500ms", "span=100ms", "span=10cs", "span=1ds", "span=100us", "span=h", "span=d", "span=7h", "span=36h", "span=24h", "span=90m", "span=1d@d", "span=1h@h", "span=1H", "span=1D", "span=1M", "span=0h", "span=-1h", "span=1.5h", ""):
    q("bin _time " + c, f"{TB}| bin _time {c} | eval t=_time | table i o t")
q("bin: _time as t", f"{TB}| bin _time span=1h as t | eval k=_time | table i o k t")
q("bin: a number by the hour", f"{TB}| bin o span=1h | table i o")
q("bin: a copy by the hour", f"{B} id<3 | eval g=_time | bin span=1h g | eval k=typeof(g) | table id g k")
q("bin: a copy by a number", f"{B} id<3 | eval g=_time | bin span=3600 g | eval k=typeof(g) | table id g k")
q("bin: min by the hour", f"{B} | stats min(_time) as f | bin span=1h f | table f")
q("bin: _time a text", f"{MK} count=3 | streamstats count as i | eval _time=case(i=1,\"abc\",i=2,\"3700\") | bin _time span=1h | eval t=_time | table i t")
q("bin: events", f"{B} id<3 | bin _time span=1d | eval t=_time | table id t")

# ---- T5c: makeresults
for c in ("makeresults", "makeresults count=3", "makeresults 3", "makeresults count=0", "makeresults count=-1", "makeresults count=x", "makeresults count=2.5", "makeresults count=02", "makeresults annotate=t", "makeresults annotate=f count=2", "makeresults splunk_server=local",
          "makeresults count=2 count=3", "makeresults format=csv data=\"a,b\n1,2\""):
    q(c, f"| {c} | eval k=_time-now(), f=_time-floor(_time) | table *")
q("makeresults: later", f"{B} id<3 | makeresults")
q("makeresults: which fields", f"{MK} | eval a=if(isnull(_indextime),\"g\",\"t\"), b=if(isnull(_raw),\"g\",\"t\"), c=if(isnull(host),\"g\",\"t\") | table a b c")

# ---- append and multisearch
q("append: order", f"{B} id<4 | table id | append [search index=main sourcetype=spl_t5a id>9 | table id]")
q("append: _time", f"{B} id=1 | append [| makeresults | eval k=1] | eval t=if(isnull(_time),\"g\",\"t\"), i=if(isnull(_indextime),\"g\",\"t\") | table id k t i")
q("append: _time taken away", f"{B} id=1 | fields - _time | append [search index=main sourcetype=spl_t5a id=2] | eval t=if(isnull(_time),\"g\",\"t\") | table id t")
q("append: first", "| append [| makeresults | eval k=1]")
q("append: nothing", f"{B} id<3 | append | table id")
q("append: maxout", f"{B} id<3 | append maxout=1 [search index=main sourcetype=spl_t5a id<4] | table id")
q("append: fails inside", f"{B} id<3 | append [| nosuchcommand] | table id")
q("append: empty", f"{B} id<3 | append [search index=main h=none] | table id")
q("append: 60000", f"{MK} | append [| makeresults count=60000] | stats count")
q("append: two", f"{MK} | eval a=1 | append [| makeresults | eval a=2] [| makeresults | eval a=3] | table a")
q("append: window", f"{B} id<3 earliest=0 | append [search index=main sourcetype=spl_t5a id=3] | table id")
q("multisearch: order", "| multisearch [search index=main sourcetype=spl_t5a id<4] [search index=main sourcetype=spl_t5a id>1 id<6] | table id")
q("multisearch: one", "| multisearch [search index=main sourcetype=spl_t5a id<4] | table id")
q("multisearch: three", "| multisearch [search index=main sourcetype=spl_t5a id=1] [search index=main sourcetype=spl_t5a id=2] [search index=main sourcetype=spl_t5a id=3] | table id")
q("multisearch: same event twice", "| multisearch [search index=main sourcetype=spl_t5a id=1] [search index=main sourcetype=spl_t5a id=1] | stats count")
q("multisearch: later", f"{B} id<3 | multisearch [search index=main sourcetype=spl_t5a id=4] [search index=main sourcetype=spl_t5a id=5] | table id")
q("multisearch: stats inside", "| multisearch [search index=main | stats count] [search index=main | stats count]")
q("multisearch: head inside", "| multisearch [search index=main sourcetype=spl_t5a | head 1] [search index=main sourcetype=spl_t5a id=5] | table id")
q("multisearch: makeresults inside", "| multisearch [| makeresults] [| makeresults]")
q("multisearch: fields", "| multisearch [search index=main sourcetype=spl_t5a id=1 | fields - _time] [search index=main sourcetype=spl_t5a id=5] | eval t=if(isnull(_time),\"g\",\"t\") | table id t")
q("multisearch: _indextime", "| multisearch [search index=main sourcetype=spl_t5a id=1] [search index=main sourcetype=spl_t5a id=5] | eval t=if(isnull(_indextime),\"g\",\"t\") | table id t")

# ---- join
A = f"{MK} count=5 | streamstats count as i | eval k=case(i=1,\"b\",i=2,\"a\",i=3,\"\",i=4,null(),i=5,\"B\"), v=\"L\".i, w=if(i=2,\"W\",null()) "
R = "[| makeresults count=7 | streamstats count as j | eval k=case(j=1,\"a\",j=2,\"b\",j=3,\"b\",j=4,\"\",j=5,null(),j=6,\"c\"), v=if(j=2,null(),\"R\".j), z=j {} | fields - _time]"
for c in ("join k", "join type=inner k", "join type=left k", "join type=outer k", "join max=0 k", "join max=2 k", "join type=left max=0 k", "join overwrite=f k", "join overwrite=f type=left k", "join overwrite=f max=0 k", "join type=right k", "join max=-1 k", "join max=x k", "join", "join type=left",
          "join k overwrite=t", "join usetime=t k", "join k v", "join nosuch", "join type=LEFT k", "join type=\"left\" k", "join overwrite=0 k", "join max=1 k"):
    q(c, f"{A}| {c} {R.format('')} | table i j k v w z")
q("join: missing only", f"{A}| join k [| makeresults | eval z=1 | fields - _time] | table i k z")
q("join: only an empty one", f"{A}| join k [| makeresults | eval k=\"\", z=1 | fields - _time] | table i k z")
q("join: nothing in it", f"{A}| join k [| makeresults | where false()] | table i k")
q("join: left, nothing in it", f"{A}| join type=left k [| makeresults | where false()] | table i k")
q("join: key kinds", f"{MK} count=3 | streamstats count as i | eval k=case(i=1,\"010\",i=2,\"10.0\",i=3,10) | join max=0 k [| makeresults | eval k=10, z=1] | table i k z")
q("join: a list", f"{MK} count=4 | streamstats count as i | eval k=case(i=1,split(\"a,b\",\",\"),i=2,split(\"b,a\",\",\"),i=3,\"a\",i=4,split(\"a,b\",\",\")) | join max=0 k [| makeresults count=2 | streamstats count as j | eval k=if(j=1,split(\"a,b\",\",\"),\"a\") | table j k] | table i j k")
q("join: _time", f"{B} id<3 | eval t0=_time | join h [| makeresults | eval h=\"web1\", _time=5] | eval t=_time | table id t")
q("join: _time of events", f"{B} id<3 | join h [search index=main sourcetype=spl_t5a id=7] | eval t=if(match(_raw,\"id=7\"),\"sub\",\"main\"), o=if(isnull(_indextime),\"g\",\"t\") | stats count by id t o _time | table id t o")
q("join: _time of events, overwrite=f", f"{B} id<3 | join overwrite=f h [search index=main sourcetype=spl_t5a id=7] | eval t=if(match(_raw,\"id=7\"),\"sub\",\"main\") | table id t")
q("join: order", f"{B} | table id h | join max=0 h [search index=main sourcetype=spl_t5a id<5 | table h u st] | table id h u st")
q("join: order by the key", f"{rows_of(['c','a','b','a','c'], 'k')} | join k [| makeresults count=3 | streamstats count as j | eval k=case(j=1,\"a\",j=2,\"b\",j=3,\"c\")] | table i j k")
q("join: a list in it", f"{MK} | eval k=\"a\", l=\"x\" | join k [| makeresults | eval k=\"a\", l=split(\"p,q\",\",\")] | table k l")
q("join: list overwrites nothing", f"{MK} | eval k=\"a\", l=split(\"p,q\",\",\") | join k [| makeresults | eval k=\"a\", l=\"\" | makemv l] | eval c=mvcount(l) | table k l c")
q("join: later first", "| join k [| makeresults | eval k=1]")
q("join: other names", f"{A}| join left=L right=R where L.k=R.k [| makeresults | eval k=\"a\"]")
q("join: twice a name", f"{A}| join k k {R.format('')} | table i j k")
q("join: extra word", f"{A}| join k, i [| makeresults | eval k=\"a\", i=2, z=9] | table i k z")
q("join: 60000", f"{MK} | eval k=60000 | join k [| makeresults count=60000 | streamstats count as k | eval z=1] | table k z")

# ---- lookup
LK = f"{MK} count=7 | streamstats count as i | eval k=case(i=1,\"web1\",i=2,\"db1\",i=3,\"WEB1\",i=4,\"\",i=6,split(\"web1,db1\",\",\"),i=7,\"webX\"), v=\"old\", n=if(i=1,null(),\"N\") "
for c in ("lookup labx.csv k OUTPUT v", "lookup labx.csv k OUTPUT v w", "lookup labx.csv k OUTPUTNEW v", "lookup labx.csv k OUTPUTNEW v as n", "lookup labx.csv k OUTPUTNEW v as n w as v", "lookup labx.csv k OUTPUTNEW v as n w as x", "lookup labx.csv k", "lookup labx.csv k OUTPUT",
          "lookup labx.csv k as k OUTPUT v as r", "lookup labx.csv k v OUTPUT w", "lookup nosuch.csv k OUTPUT v", "lookup labx.csv nosuch OUTPUT v", "lookup labx.csv nosuch as k OUTPUT v", "lookup labx.csv k OUTPUT nosuch", "lookup labx.csv k as nosuch OUTPUT v as r", "lookup local=t labx.csv k OUTPUT v",
          "lookup update=t labx.csv k OUTPUT v", "lookup labx.csv OUTPUT v", "lookup labx.csv k output v", "lookup labx.csv k OUTPUT k as kk", "lookup labx.csv k OUTPUT k", "lookup labx.csv k OUTPUT v as r v as s", "lookup labx.csv k OUTPUT v as r w as r", "lookup labx k OUTPUT v"):
    q(c, f"{LK}| {c} | table i k v w n r s x kk")
q("lookup: duplicates", f"{MK} | eval k=\"dup\" | lookup labd.csv k OUTPUT v w | eval c=mvcount(v), d=mvcount(w) | table v w c d")
q("lookup: two keys", f"{MK} count=3 | streamstats count as i | eval k=\"dup\", w=case(i=1,\"a\",i=2,\"\") | lookup labd.csv k w OUTPUT v | table i w v")
q("lookup: an empty cell", f"{MK} count=2 | streamstats count as i | eval k=if(i=1,\"\",\" sp \") | lookup labd.csv k OUTPUT v | table i v")
q("lookup: a number", f"{MK} count=3 | streamstats count as i | eval k=case(i=1,10,i=2,\"10\",i=3,\"10.0\") | lookup labd.csv k OUTPUT v | table i v")
q("lookup: only empty cells", f"{MK} | eval k=\"e\", w=\"old\" | lookup labd.csv k OUTPUT w | eval t=if(isnull(w),\"null\",\"[\".w.\"]\") | table t")
q("lookup: some empty cells", f"{MK} | eval k=\"dup\" | lookup labd.csv k OUTPUT w | eval t=mvjoin(w,\"|\"), c=mvcount(w) | table t c")
q("lookup: _time", f"{MK} | eval k=\"t\" | lookup labd.csv k OUTPUT v as _time | eval t=_time | table t")
q("lookup: many", f"{MK} | eval k=\"m\" | lookup labm.csv k OUTPUT v | eval c=mvcount(v) | table c")
q("lookup: first", "| lookup labx.csv k OUTPUT v")

# ---- inputlookup
for c in ("inputlookup labx.csv", "inputlookup labx", "inputlookup nosuch.csv", "inputlookup labx.csv where k=web1", "inputlookup labx.csv where k=WEB1", "inputlookup labx.csv where k=web*", "inputlookup labx.csv where k=\"web*\"", "inputlookup labx.csv where k!=web1", "inputlookup labx.csv where NOT k=web1",
          "inputlookup labx.csv where v>2", "inputlookup labx.csv where v>2 AND w=z", "inputlookup labx.csv where v>2 OR k=WEB1", "inputlookup labx.csv where v=4.0", "inputlookup labx.csv where v=\"4\"", "inputlookup labx.csv where w=*", "inputlookup labx.csv where NOT w=*", "inputlookup labx.csv where w!=x", "inputlookup labx.csv where w=\"\"",
          "inputlookup labx.csv where nosuch=1", "inputlookup labx.csv where NOT nosuch=1", "inputlookup labx.csv where web1", "inputlookup labx.csv where k IN (db1, web1)", "inputlookup labx.csv where (k=db1 OR k=web1) v=4", "inputlookup labx.csv where NOT v<3", "inputlookup labx.csv where v<=2", "inputlookup labx.csv where k>m", "inputlookup labx.csv where k=\"db1\"", "inputlookup labx.csv where", "inputlookup max=2 labx.csv", "inputlookup start=1 labx.csv", "inputlookup append=t labx.csv", "inputlookup append=f labx.csv", "inputlookup strict=t labx.csv",
          "inputlookup labx.csv where earliest=-1h", "inputlookup labx.csv where k=CASE(WEB1)", "inputlookup labx.csv where TERM(web1)", "inputlookup"):
    q(c, f"| {c}")
q("inputlookup: cells", "| inputlookup labd.csv | eval t=if(isnull(w),\"null\",\"[\".w.\"]\"), tk=if(isnull(k),\"null\",\"[\".k.\"]\"), i=if(isnull(_time),\"g\",\"t\") | table k tk v t i")
q("inputlookup: _time", "| inputlookup labt.csv | eval t=_time, y=typeof(_time) | table t y k")
q("inputlookup: later", f"{B} id<3 | inputlookup labx.csv")
q("inputlookup: later append", f"{B} id<3 | table id | inputlookup append=t labx.csv")

# ---- the commands that write
WR = f"{B} id<4 | table id h | "
for c in ("outputlookup labo.csv", "outputlookup append=t labo.csv", "outputlookup max=1 labo.csv", "outputlookup create_empty=f labo.csv", "outputlookup override_if_empty=f labo.csv", "outputlookup", "outputlookup nosuchdef", "outputlookup key_field=id labo.csv", "outputlookup createinapp=t labo.csv", "outputlookup output_format=splunk_mv_csv labo.csv",
          "outputcsv labo", "outputcsv", "outputcsv singlefile=t labo", "outputcsv dispatch=t labo", "outputcsv labo.csv", "outputcsv usexml=t labo", "collect index=summary", "collect index=nosuch", "collect", "collect summary", "collect index=summary testmode=t", "collect index=summary testmode=f", "collect index=summary addtime=f", "collect index=summary marker=\"a=b\"", "collect index=summary source=x sourcetype=stash", "collect index=summary output_format=hec", "collect index=summary spool=f",
          "summaryindex index=summary", "sumindex index=summary", "stash index=summary", "sendemail to=\"x@example.com\"", "sendemail", "outputlookup foo=1 labo.csv", "outputcsv append=t labo", "outputcsv create_empty=t labo"):
    q(c, f"{WR}{c}")
q("outputlookup: no rows", f"{WR}where false() | outputlookup labo.csv")
q("outputlookup: _time", f"{B} id<3 | outputlookup labo.csv | eval t=if(isnull(_time),\"g\",\"t\"), r=if(isnull(_raw),\"g\",\"t\"), x=if(isnull(_indextime),\"g\",\"t\") | table id t r x")
q("collect: _time", f"{B} id<3 | collect index=summary | eval t=if(isnull(_time),\"g\",\"t\"), r=if(isnull(_raw),\"g\",\"t\"), x=if(isnull(_indextime),\"g\",\"t\") | table id t r x")
q("collect: order", f"{B} | table id | collect index=summary")

# ---- a subsearch in a condition
q("subsearch: 12000", f"{MK} | eval k=1 | search [| makeresults count=12000 | streamstats count as j | eval k=if(j=11000,1,\"n\".j) | table k] | table k")
q("subsearch: _time in it", f"{B} [search index=main sourcetype=spl_t5a id=2] | table id")
q("subsearch: _time and id", f"{B} [search index=main sourcetype=spl_t5a id=2 | table id] | table id")
q("subsearch: format _time", "search index=main sourcetype=spl_t5a id=2 | table id h _time | format")
q("subsearch: format events", "search index=main sourcetype=spl_t5a id=2 | fields id h | format")
q("subsearch: format list", f"{MK} | eval k=split(\"a,b\",\",\"), _x=1 | format")
q("subsearch: none", f"{B} [search index=main h=none | table id] | table id")

# ---- where the user is
Z = [(n, t) for n, t in [
    ("zone: bin 1h", f"{TB}| bin _time span=1h | eval t=_time | table i o t"),
    ("zone: bin 4h", f"{TB}| bin _time span=4h | eval t=_time | table i o t"),
    ("zone: bin 7h", f"{TB}| bin _time span=7h | eval t=_time | table i o t"),
    ("zone: bin 24h", f"{TB}| bin _time span=24h | eval t=_time | table i o t"),
    ("zone: bin 48h", f"{TB}| bin _time span=48h | eval t=_time | table i o t"),
    ("zone: bin 60m", f"{TB}| bin _time span=60m | eval t=_time | table i o t"),
    ("zone: bin 1d", f"{TB}| bin _time span=1d | eval t=_time | table i o t"),
    ("zone: bin 2d", f"{TB}| bin _time span=2d | eval t=_time | table i o t"),
    ("zone: bin 3d", f"{TB}| bin _time span=3d | eval t=_time | table i o t"),
    ("zone: bin 7d", f"{TB}| bin _time span=7d | eval t=_time | table i o t"),
    ("zone: bin 1d of a number", f"{TB}| bin o span=1d | table i o"),
    ("zone: bin 86400", f"{TB}| bin _time span=86400 | eval t=_time | table i o t"),
    ("zone: now", f"{MK} | eval t=strftime(0,\"%H:%M\") | table t"),
    ("zone: tstats 1d", "| tstats count where index=main sourcetype=spl_t5a by _time span=1d | eval t=_time | table count t"),
    ("zone: tstats 1h", "| tstats count where index=main sourcetype=spl_t5a by _time span=1h | eval t=_time | table count t"),
]]


FILES = {
    "labx.csv": "k,v,w\nweb1,1,x\nWEB1,2,y\nweb1,3,\ndb1,4,z\nweb*,5,wild\n",
    "labd.csv": "k,v,w\ndup,1,a\ndup,1,b\ndup,,c\ndup,2,\n,E,q\n sp ,S,q\n10,T,q\ne,Z,\nt,5,q\n",
    "labm.csv": "k,v\n" + "".join(f"m,{i}\n" for i in range(1500)),
    "labt.csv": "_time,k\n5,a\n,b\n",
}


def files():
    import subprocess
    for name, text in FILES.items():
        subprocess.run(
            ["docker", "exec", "-i", "-u", "root", "opentide-splunk-oracle", "bash", "-c",
             f"mkdir -p /opt/splunk/etc/apps/search/lookups && cat > /opt/splunk/etc/apps/search/lookups/{name} "
             f"&& chown -R splunk:splunk /opt/splunk/etc/apps/search/lookups"],
            input=text.encode(), check=True)


def say(name, text):
    started = time.time()
    try:
        rows, errors = search(text if text.startswith("|") or text.startswith("search") else "search " + text)
    except Exception as e:
        rows, errors = [], ["CLIENT " + repr(e)]
    print("MEASURE " + json.dumps({"name": name, "query": text, "rows": rows[:40], "n": len(rows), "errors": errors[:6],
                                   "s": round(time.time() - started, 1)}, ensure_ascii=False), flush=True)


def main():
    wait()
    files()
    for line in EVENTS:
        request("/services/receivers/simple", line.encode(),
                {"index": "main", "sourcetype": "spl_t5a", "source": "spl_t5a"})
        time.sleep(1.1)
    for _ in range(60):
        rows, _ = search(f"{B} | stats count")
        if rows and rows[0].get("count") == str(len(EVENTS)):
            break
        time.sleep(5)
    say("base", f"{B} | table _time _indextime *")
    for name, text in Q:
        say(name, text)
    for tz in ("Asia/Kolkata", "America/New_York"):
        try:
            request("/servicesNS/admin/user-prefs/data/user-prefs/general", {"tz": tz})
        except Exception as e:
            print("MEASURE " + json.dumps({"name": "tz failed", "errors": [repr(e)]}), flush=True)
        for name, text in Z:
            say(name + " " + tz, text)


main()
