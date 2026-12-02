import sys, json, timeit
sys.path.insert(0, "/home/user/opentide/scripts"); sys.path.insert(0, sys.argv[1])
import bench_models as b, _proto
import opentide._native.models as m
docs = b.documents()
rule_doc, meta_doc = docs["DetectionRule_v1_1"], docs["ObjectMetadata"]
rule = _proto.rule(json.dumps(rule_doc)); meta = _proto.metadata(json.dumps(meta_doc))
nrule = m.DetectionRule_v1_1.model_validate(rule_doc); nmeta = m.ObjectMetadata.model_validate(meta_doc)
tests = {
 "rule.name (scalar)": (lambda: rule.name, lambda: nrule.name),
 "rule.techniques (list[str])": (lambda: rule.techniques, lambda: nrule.techniques),
 "rule.metadata (nested, clone per access)": (lambda: rule.metadata, lambda: nrule.metadata),
 "rule.metadata (nested, cached)": (lambda: rule.metadata_cached, lambda: nrule.metadata),
 "meta.organisation (nested, clone)": (lambda: meta.organisation, lambda: nmeta.organisation),
 "meta.organisation (nested, cached)": (lambda: meta.organisation_cached, lambda: nmeta.organisation),
 "rule.configurations (clone only, size)": (lambda: rule.configurations_size, lambda: nrule.configurations),
 "meta.contributors (list[str])": (lambda: meta.contributors, lambda: nmeta.contributors),
}
print(f"{'ns/call':<44}{'wrapper(a)':>12}{'baseline':>12}")
for k, (fa, fb) in tests.items():
    print(f"{k:<44}{b.best(fa, 300000):>12,.0f}{b.best(fb, 300000):>12,.0f}")
