"""Prototype of design (b): dataclasses generated from the models' JSON Schema."""
import json, sys
import opentide._native.models as m

def kind(prop):
    if "$ref" in prop:
        return ("one", prop["$ref"].rsplit("/", 1)[1])
    for alt in prop.get("anyOf", []):
        if "$ref" in alt and sum("$ref" in a for a in prop["anyOf"]) == 1:
            return ("one", alt["$ref"].rsplit("/", 1)[1])
        if alt.get("type") == "array" and "$ref" in alt.get("items", {}):
            return ("list", alt["items"]["$ref"].rsplit("/", 1)[1])
    it = prop.get("items", {})
    if prop.get("type") in ("array", ["array", "null"]) and "$ref" in it:
        return ("list", it["$ref"].rsplit("/", 1)[1])
    ap = prop.get("additionalProperties")
    if isinstance(ap, dict) and "$ref" in ap:
        return ("map", ap["$ref"].rsplit("/", 1)[1])
    return ("leaf", None)

schema = m.DetectionRule_v1_1.model_json_schema()
defs = dict(schema["$defs"]); defs["DetectionRule_v1_1"] = schema
om = m.ObjectMetadata.model_json_schema(); defs.update(om["$defs"]) if "$defs" in om else None; defs["ObjectMetadata"] = om
# a platform block and metadata may be unreachable from the rule: add by their own schemas
out = ["from dataclasses import dataclass", "from typing import Any", "", "def _dump(self, by_alias=False, exclude_none=False):",
       "    out = {}", "    for attr, alias, k in self._F:", "        v = getattr(self, attr)",
       "        if v is None:", "            if exclude_none: continue", "            out[alias if by_alias else attr] = None; continue",
       "        if k == 'one': v = v.model_dump(by_alias=by_alias, exclude_none=exclude_none)",
       "        elif k == 'list': v = [i.model_dump(by_alias=by_alias, exclude_none=exclude_none) for i in v]",
       "        elif k == 'map': v = {a: i.model_dump(by_alias=by_alias, exclude_none=exclude_none) for a, i in v.items()}",
       "        out[alias if by_alias else attr] = v", "    return out", ""]
names = []
for name, d in defs.items():
    cls = getattr(m, name, None)
    if cls is None or "properties" not in d: continue
    fields = cls.__tide_fields__
    names.append(name)
    out.append("@dataclass(frozen=True, slots=True, eq=True)")
    out.append(f"class {name}:")
    for attr, alias in fields:
        out.append(f"    {attr}: Any = None")
    out.append("    _F = ()")  # placeholder; slots dataclass: assign after
    out.append("")
out.append("")
for name in names:
    d = defs[name]; cls = getattr(m, name)
    rows = []
    for attr, alias in cls.__tide_fields__:
        k, ref = kind(d["properties"].get(alias, {}))
        if ref is not None and ref not in names: k, ref = "leaf", None
        rows.append((attr, alias, k, ref))
    out.append(f"{name}._F = {[(a, al, k) for a, al, k, _ in rows]!r}")
    out.append(f"{name}.model_dump = _dump")
    build = ", ".join(
        f"{a}=" + {"leaf": f"d['{a}']",
                   "one": f"None if d['{a}'] is None else {ref}._build(d['{a}'])",
                   "list": f"None if d['{a}'] is None else [{ref}._build(i) for i in d['{a}']]",
                   "map": f"{{k: {ref}._build(i) for k, i in d['{a}'].items()}}"}[k]
        for a, al, k, ref in rows)
    out.append(f"def _b_{name}(d): return {name}({build})")
    out.append(f"{name}._build = staticmethod(_b_{name})")
    out.append(f"{name}.__tide_fields__ = {cls.__tide_fields__!r}")
    out.append(f"{name}.model_validate = classmethod(lambda cls, doc, _n=_b_{name}, _c=__import__('opentide._native.models', fromlist=['x']).{name}: _n(_c.model_validate(doc).model_dump()))")
    out.append("")
sys.stdout.write("\n".join(out))
