"""Scratch measurement for session spl-t5b (#5244, T5b): what SPL's row commands give.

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


import re as _re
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


CH = ["10", "9", "010", "10.0", "1e1", "9 a", " 7", "-3", "+4", "a", "B", "", "0x1A", "10 a", "10", "a", "1a", "-", "100", "20"]
q("chart order", f"{rows_of(CH)} | chart count by v")
q("chart order turned", f"{rows_of(CH[::-1])} | chart count over v")
q("chart order lists", f"{rows_of(['b', '10', '9', 'a'])} | eval w=if(v=9,split(\"9,100\",\",\"),v) | chart count over w")
q("chart: sum only", f"{B} | chart sum(h) as s | eval k=1 | table s k")
q("chart: values none, no key", f"{B} | chart sum(id) as s")
q("chart: twice the same text", f"{B} | chart count as a, count as b by h")
q("chart: twice, no name", f"{B} | chart count, count by h")
q("chart: two functions", f"{B} | chart avg(id) as a, sum(id) as b by h")
q("chart: missing with sum", f"{B} | chart sum(id) as s by u")
q("chart: alias is the key", f"{B} | chart count as h by h")
q("stats order _time", f"{MK} count=4 | streamstats count as i | eval _time=case(i=1,5,i=2,10,i=3,100,i=4,20) | stats count by _time | eval t=_time | table t count")
q("stats order _time and h", f"{MK} count=4 | streamstats count as i | eval _time=case(i=1,5,i=2,10,i=3,100,i=4,20), h=\"x\" | stats count by h _time | eval t=_time | table t count")
q("stats order t", f"{MK} count=4 | streamstats count as i | eval t=case(i=1,5,i=2,10,i=3,100,i=4,20) | stats count by t")
q("list first", f"{MK} | eval l=split(\"x,y,z\",\",\") | stats first(l) as a last(l) as b earliest(l) as c latest(l) as d")
q("list first streamstats", f"{MK} | eval l=split(\"x,y,z\",\",\") | streamstats first(l) as a last(l) as b earliest(l) as c latest(l) as d | table a b c d")
q("list first eventstats", f"{MK} | eval l=split(\"x,y,z\",\",\") | eventstats first(l) as a last(l) as b earliest(l) as c latest(l) as d | table a b c d")
q("list first two rows", f"{MK} count=2 | streamstats count as i | eval l=if(i=1,split(\"x,y,z\",\",\"),split(\"p,q\",\",\")), _time=i | stats first(l) as a last(l) as b earliest(l) as c latest(l) as d")
q("list first two rows events", f"{B} | eval l=split(id.\",\".id.\"b\",\",\") | stats first(l) as a last(l) as b earliest(l) as c latest(l) as d")
q("numbers: blanks", f"{rows_of([' 7', '7 ', ' 7 ', '+4', '5.', '.5', '-0', '1e400', '1_000', '1,000', '٣'])} | stats sum(v) as s by i v")
q("numbers: a tab", f"{MK} | eval v=\"7\".urldecode(\"%09\"), w=urldecode(\"%09\").\"7\", x=urldecode(\"%0A\").\"7\" | stats sum(v) as a sum(w) as b sum(x) as c")
q("min of texts and lists", f"{rows_of(['b', 'B', '_', '', 'é'])} | stats min(v) as a max(v) as b")
E2 = f"{MK} count=5 | streamstats count as i | eval a=case(i=1,\"\",i=2,\"\",i=3,\"x,y\",i=4,\"x\") | eval b=a | makemv delim=\",\" a | eval a=if(i=2,\"\",a) "
q("keys: an empty list and an empty text", f"{E2}| eventstats count as c by a | table i a c")
q("keys: streamstats an empty list and an empty text", f"{E2}| streamstats count as c by a | table i a c")
q("keys: a list and its text", f"{MK} count=3 | streamstats count as i | eval a=case(i=1,split(\"x,y\",\",\"),i=2,\"x\".urldecode(\"%0A\").\"y\",i=3,split(\"y,x\",\",\")) | eventstats count as c by a | table i c")
q("keys: a list and its text, streamstats", f"{MK} count=3 | streamstats count as i | eval a=case(i=1,split(\"x,y\",\",\"),i=2,\"x\".urldecode(\"%0A\").\"y\",i=3,split(\"y,x\",\",\")) | streamstats count as c by a | table i c")
q("keys: a list and its text, join", f"{MK} count=3 | streamstats count as i | eval a=case(i=1,split(\"x,y\",\",\"),i=2,\"x\".urldecode(\"%0A\").\"y\",i=3,split(\"y,x\",\",\")), l=split(\"p,q\",\",\") | join a [| makeresults | eval a=split(\"x,y\",\",\"), z=1] | eval c=mvcount(a), d=mvcount(l) | table i c d z")
S = f"{B} | sort 0 id | "
for c in ("streamstats window=2 count as x by u", "streamstats window=2 list(id) as x by u", "streamstats window=3 list(id) as x by u", "streamstats window=2 current=f list(id) as x by h", "streamstats window=2 global=f list(id) as x by u", "streamstats window=2 list(id) as x by nosuch",
          "streamstats window=10000 count as x", "streamstats window=10001 count as x", "streamstats window=2 dc(h) as x median(id) as y range(id) as z", "streamstats window=2 current=f global=f list(id) as x by h", "streamstats sum(n) as id max(id) as y", "streamstats max(id) as z sum(z) as y",
          "eventstats max(n) as n", "eventstats sum(id) as x max(x) as y", "eventstats count as x sum(id) as x", "streamstats count as x sum(id) as x", "eventstats list(id) as x by h", "eventstats count by h h", "streamstats count by h h", "streamstats window=2 current=t global=t count as x"):
    q(c, f"{S}{c} | table id h u n x y z")
P = rows_of(["1", "2", "3", "4", "10"])
for f in ("perc100", "exactperc100", "p100", "perc99", "perc99.99", "exactperc99.99", "exactperc-1", "perc1e1", "perc0.5", "perc00", "median50", "perc.5"):
    q("one " + f, f"{P} | stats {f}(v) as a")
q("perc: squares 3000", f"{MK} count=3000 | streamstats count as i | eval k=i*i | stats perc50(k) as a perc90(k) as b exactperc50(k) as c median(k) as d dc(k) as e estdc(k) as f")
q("perc: squares 900", f"{MK} count=900 | streamstats count as i | eval k=i*i | stats perc50(k) as a perc90(k) as b exactperc50(k) as c median(k) as d dc(k) as e estdc(k) as f")
q("perc: 1500 with ties", f"{MK} count=30000 | streamstats count as i | eval k=(i*7919)%2003 | stats perc50(k) as a perc90(k) as b exactperc50(k) as c exactperc90(k) as d median(k) as e perc10(k) as f exactperc10(k) as g")
q("perc: a median of times", f"{B} id<5 | stats median(_time) as a perc50(_time) as b")
q("median: whole with a point", f"{rows_of(['1', '4', '5', '100.0'])} | stats median(v) as a perc50(v) as b")
q("median: made whole", f"{MK} count=2 | streamstats count as i | eval v=i*1.0 | stats median(v) as a perc50(v) as b")
q("median: 1e1", f"{rows_of(['1e1', '1'])} | stats median(v) as a perc50(v) as b")
q("values eval cond", f"{B} | stats values(eval(st=\"200\")) as x list(eval(st=\"200\")) as y first(eval(st=\"200\")) as z min(eval(st=\"200\")) as w avg(eval(st=\"200\")) as v")
q("stats by a wildcard", f"{B} | stats count by h*")
q("stats alias a star", f"{B} | stats count as \"a*\"")
q("stats alias _x", f"{B} | stats count as _x by h | eval y=_x")
q("stats by an own alias", f"{B} | stats count sum(id) as count by h")
q("stats two without names", f"{B} | stats count count(u) dc(u) dc(h) by h")
q("stats field with parentheses", f"{B} | stats sum(id) by h | stats max(sum(id)) as m")
q("stats field with parentheses, count", f"{B} | stats count(h) by h | stats sum(count(h)) as m")
q("stats empty with sum and by", f"{B} h=none | stats sum(id) count by h")
q("top by itself", f"{B} | top h by h")
q("top twice", f"{B} | top h h")
q("top useother by", f"{B} | top limit=1 useother=t st by h")
q("top useother two fields", f"{B} | top limit=1 useother=t st h")
q("top sum(id)", f"{B} | stats sum(id) by h | top sum(id)")
q("top list tie", f"{MK} count=3 | streamstats count as i | eval l=split(\"q,r,\".i,\",\") | top l")
q("top BY", f"{B} | top st BY h")
q("rare useother", f"{B} | rare useother=t limit=1 st")
q("rare otherstr", f"{B} | rare otherstr=x limit=1 st")
q("top limit=01", f"{B} | top limit=01 st")
q("top count by count", f"{B} | eval count=1 | top h by count")
q("top _tc", f"{B} | top h | eval k=_tc | table h k")
TS = "| tstats {} where index=main sourcetype=spl_t5a {}"
for a, b in (("sum(linecount) as a", ""), ("sum(host) as a", ""), ("avg(host) as a", ""), ("max(host) as a min(host) as b", ""), ("range(host) as a", ""), ("sumsq(_time) as a", ""), ("var(_time) as a", ""), ("median(_time) as a", ""), ("exactperc50(_time) as a", ""),
             ("fillnull_value=x count(nosuch) as c", ""), ("fillnull_value=x values(nosuch) as c", "by host"), ("fillnull_value=0 count", "by nosuch other"), ("count", "by host span=1h"), ("count span=1h", ""), ("sum(nosuch) as a count", ""), ("sum(nosuch) as a", "by host"), ("values(nosuch) as a", "by host"),
             ("count", "by _time span=1d@d"), ("count", "by _time span=100"), ("count", "by _time span=500ms"), ("count", "by _time span=3d"), ("count", "by _time span=h"), ("count as host", "by host"), ("count as a dc(host) as a", ""), ("estdc(host) as a", ""), ("first(_time) as a last(_time) as b", ""), ("latest_time(host) as a", ""), ("stdevp(linecount) as a", ""), ("", ""), ("foo=1 count", "")):
    q(f"tstats {a} / {b}", TS.format(a, b))
BN = rows_of(["+5", "0x10", "5.", ".5", "7.5", "-0.5", "-0.25", "1e20", "Infinity", "3700.5", "+3700", "1e3", "3700.0", "-3700", "7200", "99999999999999999999"])
for c in ("bin v span=5", "bin v span=0.5", "bin v span=0.25", "bin v span=1h", "bin v span=1d", "bin v span=1.50", "bin v span=100000000000000000000"):
    q(c, f"{BN} | {c} | table i v")
q("bin: a list by hours", f"{MK} count=1 | eval _time=split(\"3700,12\",\",\") | bin _time span=1h | eval t=mvcount(_time) | table t")
q("bin: over the other", f"{B} id<3 | bin id span=5 as h | table id h")
q("bin: missing as", f"{B} id<3 | bin nosuch span=5 as h | table id h")
q("bin: missing as, some", f"{B} | bin n span=5 as h | table id n h")
q("bin: as _time", f"{B} id<3 | bin id span=5 as _time | eval t=_time | table id t")
q("bin: -10.3 by 500ms", f"{MK} | eval _time=-10.3 | bin _time span=500ms | eval t=_time | table t")
q("bin: 3d far", f"{MK} count=3 | streamstats count as i | eval _time=86400*(i+100)+7 | bin _time span=3d | eval t=_time/86400 | table i t")
# ---- multisearch: what may stand in it
for c in ("where id>1", "eval k=1", "table id", "fields id", "rename id as k", "fillnull id", "fillnull", "reverse", "sort id", "dedup id", "makemv v", "nomv v", "mvexpand v", "strcat id h k", "convert num(id)", "regex h=\"w\"", "rex \"(?<k>.)\"", "streamstats count", "eventstats count", "bin _time span=1h", "bin id span=5",
          "bin id", "lookup labx.csv k as h OUTPUT v", "append [search index=main]", "join h [search index=main]", "search id>1", "noop", "head 1", "tail 1", "top h", "collect index=summary", "outputlookup labo.csv", "spath", "addinfo", "tags", "multireport", "fieldformat id=id", "require", "chart count", "outputcsv x", "sendemail to=a", "highlight web1"):
    q("inside: " + c, f"| multisearch [search index=main sourcetype=spl_t5a id<3 | {c}] [search index=main sourcetype=spl_t5a id=5] | eval k2=1 | table id")
q("multisearch: ties", "| multisearch [search index=main sourcetype=spl_t5a id<4 | eval _time=100, s=1] [search index=main sourcetype=spl_t5a id<4 | eval _time=100, s=2] | table s id")
q("multisearch: set times", "| multisearch [search index=main sourcetype=spl_t5a id<4 | eval _time=id, s=1] [search index=main sourcetype=spl_t5a id<4 | eval _time=10-id, s=2] | table s id _time")
q("multisearch: no pipe", "multisearch [search index=main sourcetype=spl_t5a id<4] [search index=main sourcetype=spl_t5a id=5] | table id")
q("multisearch: 60", "| multisearch [search index=main sourcetype=spl_t5a id<4] [search index=main sourcetype=spl_t5a id=5] | streamstats count as c | table id c")
# ---- join
A = f"{MK} count=3 | streamstats count as i | eval k=i, _x=if(i=1,\"mx\",null()), v=if(i=1,\"mv\",null()) "
R = "[| makeresults count=3 | streamstats count as j | eval k=j, _x=\"sx\", _y=\"sy\", v=\"sv\", _time=5 | fields k _x _y v _time _*]"
SHOW = "eval x=_x, y=_y, t=if(_time=5,\"sub\",if(isnull(_time),\"none\",\"main\")) | table i k v x y t"
for o in ("", "overwrite=f ", "type=left ", "max=0 "):
    q("join internal " + o, f"{A}| join {o}k {R} | {SHOW}")
    q("join internal, no _time " + o, f"{A}| fields - _time | join {o}k {R} | {SHOW}")
q("join on _time", f"{B} id<4 | join _time [search index=main sourcetype=spl_t5a id<3 | eval z=id | fields _time z] | table id z")
q("join on _x", f"{MK} | eval _x=1 | join _x [| makeresults | eval _x=1, z=2] | eval x=_x | table x z")
q("join: an empty list key", f"{MK} count=2 | streamstats count as i | eval k=if(i=1,\"\",null()) | makemv k | join k [| makeresults | eval k=\"\", z=1] | eval c=mvcount(k) | table i c z")
q("join: a list by overwrite=f", f"{MK} | eval k=1 | join overwrite=f k [| makeresults | eval k=1, l=split(\"p,q\",\",\")] | eval c=mvcount(l) | table c l")
q("join: a list of the other side stays", f"{MK} | eval k=1, l=split(\"p,q\",\",\") | join k [| makeresults | eval k=1, z=1] | eval c=mvcount(l) | table c l")
q("join: unmatched list stays", f"{MK} | eval k=split(\"p,q\",\",\") | join type=left k [| makeresults | eval k=1, z=1] | eval c=mvcount(k) | table c k")
q("join: indextime", f"{B} id<3 | fields - _indextime | join h [search index=main sourcetype=spl_t5a id=7] | eval t=if(isnull(_indextime),\"g\",\"t\"), r=if(isnull(_raw),\"g\",\"t\") | table id t r")
q("join: a wildcard", f"{MK} | eval ka=1, kb=2 | join k* [| makeresults | eval ka=1, kb=3, z=1] | table ka kb z")
q("join: a number", f"{MK} | eval k=1.50 | join k [| makeresults | eval k=\"1.50\", z=1] | table k z")
q("join: fails inside", f"{MK} | eval k=1 | join k [| makeresults | eval k=nosuch(1)]")
q("append: fails inside", f"{MK} | append [| makeresults | eval k=nosuch(1)]")
q("append: fails inside, a file", f"{MK} | append [| inputlookup nosuch.csv]")
q("append: stats after nothing", "| append [| makeresults | eval k=1] | stats count")
# ---- lookup
L = "| makeresults | eval k={}, v=\"old\", n=null() | {}| table k v w n t c"
q("lookup: order of values", L.format('split("db1,web1",",")', 'lookup labx.csv k OUTPUT v '))
q("lookup: a value twice", L.format('split("web1,web1",",")', 'lookup labx.csv k OUTPUT v '))
q("lookup: one without a match", L.format('split("web1,no",",")', 'lookup labx.csv k OUTPUT v '))
q("lookup: an empty list", L.format('""', 'makemv k | lookup labx.csv k OUTPUT v '))
q("lookup: many, the last", L.format('"m"', 'lookup labm.csv k OUTPUT v | eval t=mvindex(v,-1), c=mvcount(v), v="" '))
q("lookup: many, two values", L.format('split("m,web1",",")', 'lookup labm.csv k OUTPUT v | eval t=mvindex(v,-1), c=mvcount(v), v="" '))
q("lookup: OUTPUTNEW over an empty text", L.format('"web1"', 'eval v="" | lookup labx.csv k OUTPUTNEW v '))
q("lookup: OUTPUTNEW over an empty list", L.format('"web1"', 'eval v="" | makemv v | lookup labx.csv k OUTPUTNEW v '))
q("lookup: OUTPUTNEW, nothing matches", L.format('"no"', 'lookup labx.csv k OUTPUTNEW v as n '))
q("lookup: two keys, one missing", L.format('"dup"', 'lookup labd.csv k w OUTPUT v '))
q("lookup: two keys, one empty", L.format('"dup"', 'eval w="" | lookup labd.csv k w OUTPUT v '))
q("lookup: two keys, both", L.format('"dup"', 'eval w="b" | lookup labd.csv k w OUTPUT v '))
q("lookup: two keys, a list", L.format('"dup"', 'eval w=split("b,a",",") | lookup labd.csv k w OUTPUT v '))
q("lookup: two keys, two lists", L.format('split("dup,t",",")', 'eval w=split("q,a",",") | lookup labd.csv k w OUTPUT v '))
q("lookup: a key by _time", "| makeresults | eval _time=5 | lookup labt.csv _time OUTPUT k | table k")
q("lookup: output where the cell is empty", L.format('"dup"', 'lookup labd.csv k OUTPUT v w | eval t=mvjoin(v,"|") '))
q("lookup: overwrite with an empty cell", L.format('"e"', 'eval w="old" | lookup labd.csv k OUTPUT v w '))
q("inputlookup: where a list of or", "| inputlookup labx.csv where (k=db1) OR (NOT w=*)")
q("inputlookup: where a field compared with quotes", "| inputlookup labx.csv where \"k\"=db1")
q("inputlookup: then _time", "| inputlookup labx.csv | eval t=if(isnull(_time),\"g\",\"t\") | table k t")
q("sendemail", f"{B} id<3 | sendemail to=x@example.com sendresults=t")
AGAIN = json.loads('[["agg count as h by h", "search index=main sourcetype=spl_t5a | stats count as h by h"], ["agg by twice", "search index=main sourcetype=spl_t5a | stats count by h h"], ["agg same alias", "search index=main sourcetype=spl_t5a | stats count as x, sum(id) as x"], ["agg same alias turned", "search index=main sourcetype=spl_t5a | stats sum(id) as x, count as x"], ["agg alias of a default", "search index=main sourcetype=spl_t5a | stats sum(id) as count, count"], ["same: chart", "search index=main sourcetype=spl_t5a | chart avg(id) as a, mean(id) as b by h"], ["eval in: count(eval(n))", "search index=main sourcetype=spl_t5a | stats count(eval(n))"], ["eval in: count(eval(n>5))", "search index=main sourcetype=spl_t5a | stats count(eval(n>5))"], ["eval in: sum(eval(id*2))", "search index=main sourcetype=spl_t5a | stats sum(eval(id*2))"], ["empty: values", "search index=main sourcetype=spl_t5a h=none | stats values(n) as s"], ["empty: list", "search index=main sourcetype=spl_t5a h=none | stats list(n) as s"], ["empty: by", "search index=main sourcetype=spl_t5a h=none | stats count by h"], ["empty: eventstats", "search index=main sourcetype=spl_t5a h=none | eventstats count"], ["empty: chart over", "search index=main sourcetype=spl_t5a h=none | chart count over h"], ["empty: tstats by", "| tstats count where index=main sourcetype=nosuch by host"], ["empty: tstats min", "| tstats min(_time) as a where index=main sourcetype=nosuch"], ["empty: top", "search index=main sourcetype=spl_t5a h=none | top h"], ["first: eventstats count", "| eventstats count"], ["first: chart count", "| chart count"], ["first: top", "| top a"], ["first: bin", "| bin _time span=1h"], ["nothing read: sum", "search index=main sourcetype=spl_t5a | stats sum(nosuch) as s | eval k=1 | table s k"], ["nothing read: sum texts", "search index=main sourcetype=spl_t5a | stats sum(h) as s | eval k=1 | table s k"], ["nothing read: values", "search index=main sourcetype=spl_t5a | stats values(nosuch) as s | eval k=1 | table s k"], ["stats: an unknown option", "search index=main sourcetype=spl_t5a | stats foo=1 count"], ["stats: where", "search index=main sourcetype=spl_t5a | stats count by h where count>3"], ["perc 100", "| makeresults | eval v=split(\\"1|2|3|4|10\\", \\"|\\") | mvexpand v | streamstats count as i | eval v=if(v=\\"NULL\\", null(), v) | stats perc100(v) as a exactperc100(v) as b p100(v) as c"], ["perc 101", "| makeresults | eval v=split(\\"1|2|3|4|10\\", \\"|\\") | mvexpand v | streamstats count as i | eval v=if(v=\\"NULL\\", null(), v) | stats perc101(v) as a exactperc101(v) as b p101(v) as c"], ["perc -1", "| makeresults | eval v=split(\\"1|2|3|4|10\\", \\"|\\") | mvexpand v | streamstats count as i | eval v=if(v=\\"NULL\\", null(), v) | stats perc-1(v) as a exactperc-1(v) as b p-1(v) as c"], ["perc: by position", "| makeresults count=12 | streamstats count as i | stats perc90(i) as a exactperc90(i) as b exactperc99(i) as c exactperc100(i) as d exactperc0(i) as e exactperc5(i) as f median(i) as g perc75(i) as h"], ["perc: no number", "| makeresults | eval v=split(\\"1|2|3|4|10\\", \\"|\\") | mvexpand v | streamstats count as i | eval v=if(v=\\"NULL\\", null(), v) | stats perc(v) as a"], ["stats: rate", "search index=main sourcetype=spl_t5a | stats rate(id) as a rate_avg(id) as b per_hour(id) as c estdc_error(id) as d"], ["chart: by three", "search index=main sourcetype=spl_t5a | chart count by h st u"], ["chart: over two", "search index=main sourcetype=spl_t5a | chart count over h st"], ["eventstats: over the key", "search index=main sourcetype=spl_t5a id<5 | eventstats count as h by h | table id h"], ["streamstats time_window=2s count", "search index=main sourcetype=spl_t5a | sort 0 id | streamstats time_window=2s count | table id h u n count x y z w"], ["streamstats current=x count", "search index=main sourcetype=spl_t5a | sort 0 id | streamstats current=x count | table id h u n count x y z w"], ["streamstats window=-1 count", "search index=main sourcetype=spl_t5a | sort 0 id | streamstats window=-1 count | table id h u n count x y z w"], ["streamstats window=2.5 count", "search index=main sourcetype=spl_t5a | sort 0 id | streamstats window=2.5 count | table id h u n count x y z w"], ["streamstats: over the key", "search index=main sourcetype=spl_t5a | sort 0 id | streamstats count as h by h | table id h"], ["streamstats: big window", "| makeresults count=10 | streamstats count as i | streamstats window=20000 sum(i) as s | tail 1 | table s"], ["top 2 v limit=3", "| makeresults | eval v=split(\\"b|a|c|a|d|B|10|9|e|f|g|h|NULL|\\", \\"|\\") | mvexpand v | streamstats count as i | eval v=if(v=\\"NULL\\", null(), v) | top 2 v limit=3"], ["top v countfield=v", "| makeresults | eval v=split(\\"b|a|c|a|d|B|10|9|e|f|g|h|NULL|\\", \\"|\\") | mvexpand v | streamstats count as i | eval v=if(v=\\"NULL\\", null(), v) | top v countfield=v"], ["top v countfield=a percentfield=a", "| makeresults | eval v=split(\\"b|a|c|a|d|B|10|9|e|f|g|h|NULL|\\", \\"|\\") | mvexpand v | streamstats count as i | eval v=if(v=\\"NULL\\", null(), v) | top v countfield=a percentfield=a"], ["top -1 v", "| makeresults | eval v=split(\\"b|a|c|a|d|B|10|9|e|f|g|h|NULL|\\", \\"|\\") | mvexpand v | streamstats count as i | eval v=if(v=\\"NULL\\", null(), v) | top -1 v"], ["top limit=x v", "| makeresults | eval v=split(\\"b|a|c|a|d|B|10|9|e|f|g|h|NULL|\\", \\"|\\") | mvexpand v | streamstats count as i | eval v=if(v=\\"NULL\\", null(), v) | top limit=x v"], ["top", "| makeresults | eval v=split(\\"b|a|c|a|d|B|10|9|e|f|g|h|NULL|\\", \\"|\\") | mvexpand v | streamstats count as i | eval v=if(v=\\"NULL\\", null(), v) | top"], ["top 1", "| makeresults | eval v=split(\\"b|a|c|a|d|B|10|9|e|f|g|h|NULL|\\", \\"|\\") | mvexpand v | streamstats count as i | eval v=if(v=\\"NULL\\", null(), v) | top 1"], ["top v*", "| makeresults | eval v=split(\\"b|a|c|a|d|B|10|9|e|f|g|h|NULL|\\", \\"|\\") | mvexpand v | streamstats count as i | eval v=if(v=\\"NULL\\", null(), v) | top v*"], ["top limit=3 v by nosuch", "| makeresults | eval v=split(\\"b|a|c|a|d|B|10|9|e|f|g|h|NULL|\\", \\"|\\") | mvexpand v | streamstats count as i | eval v=if(v=\\"NULL\\", null(), v) | top limit=3 v by nosuch"], ["top: a field named count", "search index=main sourcetype=spl_t5a | eval count=h | top count"], ["top: a field named count, showcount=f", "search index=main sourcetype=spl_t5a | eval count=h | top count showcount=f"], ["top: a field named percent", "search index=main sourcetype=spl_t5a | eval percent=h | top percent"], ["tstats count / by nosuch", "| tstats count where index=main sourcetype=spl_t5a by nosuch"], ["tstats fillnull_value=\\"\\" count / by nosuch", "| tstats fillnull_value=\\"\\" count where index=main sourcetype=spl_t5a by nosuch"], ["tstats avg(_time) as a / ", "| tstats avg(_time) as a where index=main sourcetype=spl_t5a "], ["tstats sum(_time) as a / ", "| tstats sum(_time) as a where index=main sourcetype=spl_t5a "], ["tstats append=t count / ", "| tstats append=t count where index=main sourcetype=spl_t5a "], ["tstats count(eval(host=\\"a\\")) as x / ", "| tstats count(eval(host=\\"a\\")) as x where index=main sourcetype=spl_t5a "], ["tstats count avg(_time) as a mean(_time) as b / ", "| tstats count avg(_time) as a mean(_time) as b where index=main sourcetype=spl_t5a "], ["tstats list(host) as a / ", "| tstats list(host) as a where index=main sourcetype=spl_t5a "], ["tstats stdev(_time) as a / ", "| tstats stdev(_time) as a where index=main sourcetype=spl_t5a "], ["tstats perc50(_time) as a median(_time) as b / ", "| tstats perc50(_time) as a median(_time) as b where index=main sourcetype=spl_t5a "], ["tstats count as c / by host host", "| tstats count as c where index=main sourcetype=spl_t5a by host host"], ["tstats  / by host", "| tstats  where index=main sourcetype=spl_t5a by host"], ["tstats: later", "search index=main sourcetype=spl_t5a | tstats count where index=main"], ["tstats: a model", "| tstats count from datamodel=Endpoint.Processes"], ["bin v span=0", "| makeresults | eval v=split(\\"3|10|2.5|-4|x||NULL|0|5|-5|10.0|1e1|010| 7|12.75\\", \\"|\\") | mvexpand v | streamstats count as i | eval v=if(v=\\"NULL\\", null(), v) | bin v span=0 | table i v w"], ["bin v span=-5", "| makeresults | eval v=split(\\"3|10|2.5|-4|x||NULL|0|5|-5|10.0|1e1|010| 7|12.75\\", \\"|\\") | mvexpand v | streamstats count as i | eval v=if(v=\\"NULL\\", null(), v) | bin v span=-5 | table i v w"], ["bin v i span=5", "| makeresults | eval v=split(\\"3|10|2.5|-4|x||NULL|0|5|-5|10.0|1e1|010| 7|12.75\\", \\"|\\") | mvexpand v | streamstats count as i | eval v=if(v=\\"NULL\\", null(), v) | bin v i span=5 | table i v w"], ["bin", "| makeresults | eval v=split(\\"3|10|2.5|-4|x||NULL|0|5|-5|10.0|1e1|010| 7|12.75\\", \\"|\\") | mvexpand v | streamstats count as i | eval v=if(v=\\"NULL\\", null(), v) | bin | table i v w"], ["bin span=5", "| makeresults | eval v=split(\\"3|10|2.5|-4|x||NULL|0|5|-5|10.0|1e1|010| 7|12.75\\", \\"|\\") | mvexpand v | streamstats count as i | eval v=if(v=\\"NULL\\", null(), v) | bin span=5 | table i v w"], ["bin _time span=0.5", "| makeresults count=6 | streamstats count as i | eval _time=case(i=1,1767225600,i=2,1767229199.5,i=3,1767232799,i=4,1767311999,i=5,1772323200,i=6,-10), o=_time | bin _time span=0.5 | eval t=_time | table i o t"], ["bin _time span=0h", "| makeresults count=6 | streamstats count as i | eval _time=case(i=1,1767225600,i=2,1767229199.5,i=3,1767232799,i=4,1767311999,i=5,1772323200,i=6,-10), o=_time | bin _time span=0h | eval t=_time | table i o t"], ["bin _time span=-1h", "| makeresults count=6 | streamstats count as i | eval _time=case(i=1,1767225600,i=2,1767229199.5,i=3,1767232799,i=4,1767311999,i=5,1772323200,i=6,-10), o=_time | bin _time span=-1h | eval t=_time | table i o t"], ["bin _time span=1.5h", "| makeresults count=6 | streamstats count as i | eval _time=case(i=1,1767225600,i=2,1767229199.5,i=3,1767232799,i=4,1767311999,i=5,1772323200,i=6,-10), o=_time | bin _time span=1.5h | eval t=_time | table i o t"], ["makeresults count=0", "| makeresults count=0 | eval k=_time-now(), f=_time-floor(_time) | table *"], ["makeresults count=-1", "| makeresults count=-1 | eval k=_time-now(), f=_time-floor(_time) | table *"], ["makeresults count=x", "| makeresults count=x | eval k=_time-now(), f=_time-floor(_time) | table *"], ["makeresults count=2.5", "| makeresults count=2.5 | eval k=_time-now(), f=_time-floor(_time) | table *"], ["makeresults count=2 count=3", "| makeresults count=2 count=3 | eval k=_time-now(), f=_time-floor(_time) | table *"], ["makeresults: later", "search index=main sourcetype=spl_t5a id<3 | makeresults"], ["append: first", "| append [| makeresults | eval k=1]"], ["append: nothing", "search index=main sourcetype=spl_t5a id<3 | append | table id"], ["multisearch: one", "| multisearch [search index=main sourcetype=spl_t5a id<4] | table id"], ["multisearch: stats inside", "| multisearch [search index=main | stats count] [search index=main | stats count]"], ["multisearch: head inside", "| multisearch [search index=main sourcetype=spl_t5a | head 1] [search index=main sourcetype=spl_t5a id=5] | table id"], ["multisearch: makeresults inside", "| multisearch [| makeresults] [| makeresults]"], ["join", "| makeresults count=5 | streamstats count as i | eval k=case(i=1,\\"b\\",i=2,\\"a\\",i=3,\\"\\",i=4,null(),i=5,\\"B\\"), v=\\"L\\".i, w=if(i=2,\\"W\\",null()) | join [| makeresults count=7 | streamstats count as j | eval k=case(j=1,\\"a\\",j=2,\\"b\\",j=3,\\"b\\",j=4,\\"\\",j=5,null(),j=6,\\"c\\"), v=if(j=2,null(),\\"R\\".j), z=j  | fields - _time] | table i j k v w z"], ["join k v", "| makeresults count=5 | streamstats count as i | eval k=case(i=1,\\"b\\",i=2,\\"a\\",i=3,\\"\\",i=4,null(),i=5,\\"B\\"), v=\\"L\\".i, w=if(i=2,\\"W\\",null()) | join k v [| makeresults count=7 | streamstats count as j | eval k=case(j=1,\\"a\\",j=2,\\"b\\",j=3,\\"b\\",j=4,\\"\\",j=5,null(),j=6,\\"c\\"), v=if(j=2,null(),\\"R\\".j), z=j  | fields - _time] | table i j k v w z"], ["join: nothing in it", "| makeresults count=5 | streamstats count as i | eval k=case(i=1,\\"b\\",i=2,\\"a\\",i=3,\\"\\",i=4,null(),i=5,\\"B\\"), v=\\"L\\".i, w=if(i=2,\\"W\\",null()) | join k [| makeresults | where false()] | table i k"], ["join: later first", "| join k [| makeresults | eval k=1]"], ["lookup nosuch.csv k OUTPUT v", "| makeresults count=7 | streamstats count as i | eval k=case(i=1,\\"web1\\",i=2,\\"db1\\",i=3,\\"WEB1\\",i=4,\\"\\",i=6,split(\\"web1,db1\\",\\",\\"),i=7,\\"webX\\"), v=\\"old\\", n=if(i=1,null(),\\"N\\") | lookup nosuch.csv k OUTPUT v | table i k v w n r s x kk"], ["lookup labx.csv nosuch OUTPUT v", "| makeresults count=7 | streamstats count as i | eval k=case(i=1,\\"web1\\",i=2,\\"db1\\",i=3,\\"WEB1\\",i=4,\\"\\",i=6,split(\\"web1,db1\\",\\",\\"),i=7,\\"webX\\"), v=\\"old\\", n=if(i=1,null(),\\"N\\") | lookup labx.csv nosuch OUTPUT v | table i k v w n r s x kk"], ["lookup labx.csv nosuch as k OUTPUT v", "| makeresults count=7 | streamstats count as i | eval k=case(i=1,\\"web1\\",i=2,\\"db1\\",i=3,\\"WEB1\\",i=4,\\"\\",i=6,split(\\"web1,db1\\",\\",\\"),i=7,\\"webX\\"), v=\\"old\\", n=if(i=1,null(),\\"N\\") | lookup labx.csv nosuch as k OUTPUT v | table i k v w n r s x kk"], ["lookup labx.csv k OUTPUT nosuch", "| makeresults count=7 | streamstats count as i | eval k=case(i=1,\\"web1\\",i=2,\\"db1\\",i=3,\\"WEB1\\",i=4,\\"\\",i=6,split(\\"web1,db1\\",\\",\\"),i=7,\\"webX\\"), v=\\"old\\", n=if(i=1,null(),\\"N\\") | lookup labx.csv k OUTPUT nosuch | table i k v w n r s x kk"], ["lookup labx.csv OUTPUT v", "| makeresults count=7 | streamstats count as i | eval k=case(i=1,\\"web1\\",i=2,\\"db1\\",i=3,\\"WEB1\\",i=4,\\"\\",i=6,split(\\"web1,db1\\",\\",\\"),i=7,\\"webX\\"), v=\\"old\\", n=if(i=1,null(),\\"N\\") | lookup labx.csv OUTPUT v | table i k v w n r s x kk"], ["lookup labx k OUTPUT v", "| makeresults count=7 | streamstats count as i | eval k=case(i=1,\\"web1\\",i=2,\\"db1\\",i=3,\\"WEB1\\",i=4,\\"\\",i=6,split(\\"web1,db1\\",\\",\\"),i=7,\\"webX\\"), v=\\"old\\", n=if(i=1,null(),\\"N\\") | lookup labx k OUTPUT v | table i k v w n r s x kk"], ["lookup: first", "| lookup labx.csv k OUTPUT v"], ["inputlookup labx.csv where w=\\"\\"", "| inputlookup labx.csv where w=\\"\\""], ["inputlookup labx.csv where nosuch=1", "| inputlookup labx.csv where nosuch=1"], ["inputlookup labx.csv where", "| inputlookup labx.csv where"], ["inputlookup labx.csv where earliest=-1h", "| inputlookup labx.csv where earliest=-1h"], ["inputlookup: later", "search index=main sourcetype=spl_t5a id<3 | inputlookup labx.csv"], ["outputlookup", "search index=main sourcetype=spl_t5a id<4 | table id h | outputlookup"], ["outputlookup nosuchdef", "search index=main sourcetype=spl_t5a id<4 | table id h | outputlookup nosuchdef"], ["outputlookup key_field=id labo.csv", "search index=main sourcetype=spl_t5a id<4 | table id h | outputlookup key_field=id labo.csv"], ["collect summary", "search index=main sourcetype=spl_t5a id<4 | table id h | collect summary"], ["outputlookup foo=1 labo.csv", "search index=main sourcetype=spl_t5a id<4 | table id h | outputlookup foo=1 labo.csv"], ["outputlookup: no rows", "search index=main sourcetype=spl_t5a id<4 | table id h | where false() | outputlookup labo.csv"], ["subsearch: 12000", "| makeresults | eval k=1 | search [| makeresults count=12000 | streamstats count as j | eval k=if(j=11000,1,\\"n\\".j) | table k] | table k"], ["subsearch: none", "search index=main sourcetype=spl_t5a [search index=main h=none | table id] | table id"]]')
for n, t in AGAIN:
    q("again: " + n, t)
Z = []


FILES = {
    "labx.csv": "k,v,w\nweb1,1,x\nWEB1,2,y\nweb1,3,\ndb1,4,z\nweb*,5,wild\n",
    "labd.csv": "k,v,w\ndup,1,a\ndup,1,b\ndup,,c\ndup,2,\n,E,q\n sp ,S,q\n10,T,q\ne,Z,\nt,5,q\n",
    "labm.csv": "k,v\n" + "".join(f"m,{i}\n" for i in range(1500)),
    "labt.csv": "_time,k\n5,a\n,b\n",
}


# ---- the third round: up to where a percentile is exact
Q[:] = []
Z[:] = []
for n in (12, 20, 30, 50, 75, 99, 100, 101, 120, 150, 200, 201, 250, 300, 400, 500, 501, 700, 1000, 1001):
    q(f"exact: {n}", f"{MK} count={n} | streamstats count as i | eval k=i*i | stats perc50(k) as a perc90(k) as b perc99(k) as c exactperc90(k) as d median(k) as e perc10(k) as f")
    q(f"exact, other order: {n}", f"{MK} count={n} | streamstats count as i | eval k=((i*7919)%{n}+1)*((i*7919)%{n}+1) | stats perc50(k) as a perc90(k) as b perc99(k) as c exactperc90(k) as d median(k) as e perc10(k) as f dc(k) as g")
for m in (5, 20, 50, 90):
    q(f"exact, ties: {m}", f"{MK} count=2000 | streamstats count as i | eval k=(i%{m})*(i%{m}) | stats perc50(k) as a perc90(k) as b perc99(k) as c exactperc90(k) as d median(k) as e perc10(k) as f")
q("exact, events", f"{MK} count=400 | streamstats count as i | eval k=i*i | eventstats perc90(k) as a | streamstats perc90(k) as b | tail 1 | table a b")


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
    if not rows and not errors:
        try:
            raw = json.loads(request("/services/search/jobs", {"search": text, "output_mode": "json", "exec_mode": "oneshot",
                                                                "earliest_time": "0", "latest_time": "+10y"}))
            errors = ["ONESHOT %s: %s" % (m.get("type"), m.get("text")) for m in raw.get("messages", [])] or ["EMPTY"]
        except urllib.error.HTTPError as e:
            errors = ["HTTP %s: %s" % (e.code, e.read().decode(errors="replace")[:400])]
        except Exception as e:
            errors = ["CLIENT " + repr(e)]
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
