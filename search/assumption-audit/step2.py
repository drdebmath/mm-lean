"""Step 2 table: per axes type and field, the values the generator fills when the survey variant
records nothing, whether the value is the survey's level 0, and whether the family's survey entry
lists the axis in `ignore_axes`.  Prints markdown."""
import json, os, glob, collections
HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
d = json.load(open(os.path.join(HERE, "axes.json")))
ign = {}
for f in glob.glob(os.path.join(ROOT, "ownscratch/pinned/data/problems/*/*.json")):
    x = json.load(open(f)); ign[x["id"]] = set(x.get("ignore_axes") or [])
proved = collections.Counter()
for k, (cls, v) in d["rows"].items():
    if cls == "proved": proved[(k.split("/")[0], v)] += 1
tab = collections.defaultdict(lambda: collections.defaultdict(list))
for r in d["axes"]:
    for fld, i in r["defaults"].items():
        if fld in ("faultsConsistent",): continue
        sax = i["survey_axis"]
        if sax is None: status = "no survey axis"
        elif not i["axis_of_family"]: status = "axis not in family"
        elif i["survey_value"] in i["level0"]: status = "level 0"
        else: status = "ABOVE level 0 (level %s; level 0 = %s)" % (i["level"], "/".join(i["level0"]))
        if sax and sax in ign[r["family"]]: status += "; family ignores axis"
        tab[r["type"]][(fld, i["value"], status)].append(r)
print("| axes type | field | default value | status | variants | families (PROVED rows) |")
print("|---|---|---|---|---|---|")
for t in sorted(tab):
    for (fld, val, st), rs in sorted(tab[t].items()):
        fams = collections.Counter(r["family"] for r in rs)
        p = collections.Counter()
        for r in rs: p[r["family"]] += proved[(r["family"], r["lean_variant"])]
        print("| %s | %s | `%s` | %s | %d | %s |" % (t, fld, val, st, len(rs),
              ", ".join("%s %d (%d)" % (f, n, p[f]) for f, n in sorted(fams.items()))))
