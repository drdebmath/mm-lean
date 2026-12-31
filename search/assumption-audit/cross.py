"""Step 3 of the assumption audit: join the engine findings (FLAGS: axes values that an engine
ignores or reads as another value) with the rows booked PROVED / restricted.

    .venv/bin/python search/assumption-audit/cross.py
"""
import json, os, collections
HERE = os.path.dirname(os.path.abspath(__file__))
d = json.load(open(os.path.join(HERE, "axes.json")))

# (axes type, field, value, builder or "*", class, short note) -- filled from the engine reading
FLAGS = json.load(open(os.path.join(HERE, "flags.json"))) if os.path.exists(
    os.path.join(HERE, "flags.json")) else []

def kind(name):
    if name.startswith("obligation_lb_"): return "lb"
    if name.startswith("obligation_optimal_"): return "opt"
    if name.startswith("open_"): return "open"
    return "ub"

rows_by_var = collections.defaultdict(list)
for k, (cls, v) in d["rows"].items():
    fam, name = k.split("/")
    rows_by_var[(fam, v)].append((name, cls, kind(name)))

for f in FLAGS:
    typ, field, value, builder, klass, note = f
    hits = []
    for r in d["axes"]:
        if r["type"] != typ or r["fields"].get(field) != value:
            continue
        bs = {b for _m, b in r["models"]}
        if builder != "*" and builder not in bs:
            continue
        for name, cls, kd in rows_by_var[(r["family"], r["lean_variant"])]:
            if cls in ("proved", "restricted"):
                hits.append((r["family"], r["lean_variant"], name, cls, kd,
                             "recorded" if field in r["recorded_fields"] else "default"))
    c = collections.Counter((h[3], h[4]) for h in hits)
    print("## %s.%s = %s [%s] (%s): %s" % (typ, field, value, builder, klass, note))
    print("   rows:", dict(c))
    for h in hits:
        print("   ", *h)
