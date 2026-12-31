"""PROVED / restricted rows per family and variant, with the kind of the row
(ub = a result's upper bound, lb = a lower bound, opt = optimality, open = open question)."""
import json, os, collections, sys
HERE = os.path.dirname(os.path.abspath(__file__))
d = json.load(open(os.path.join(HERE, "axes.json")))
def kind(name):
    if name.startswith("obligation_lb_"): return "lb"
    if name.startswith("obligation_optimal_"): return "opt"
    if name.startswith("open_"): return "open"
    return "ub"
tab = collections.defaultdict(collections.Counter)
for k, (cls, v) in d["rows"].items():
    fam, name = k.split("/")
    if cls in ("proved", "restricted"):
        tab[(fam, v)][(cls, kind(name))] += 1
fams = sys.argv[1:]
for (fam, v), c in sorted(tab.items()):
    if fams and fam not in fams: continue
    print("%-28s %-40s %s" % (fam, v, " ".join("%s:%s=%d" % (a, b, n) for (a, b), n in sorted(c.items()))))
