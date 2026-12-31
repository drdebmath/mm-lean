"""Step 2 of the assumption audit: for every axes_<v>, the fields the survey variant does
not record, their value, and whether the value is above the survey's level 0.
Reads axes.json (written by axes_table.py)."""
import json, os, collections
HERE = os.path.dirname(os.path.abspath(__file__))
d = json.load(open(os.path.join(HERE, "axes.json")))
proved = collections.Counter(); restricted = collections.Counter()
for k, (cls, v) in d["rows"].items():
    fam = k.split("/")[0]
    if cls == "proved": proved[(fam, v)] += 1
    if cls == "restricted": restricted[(fam, v)] += 1
strong = collections.defaultdict(list)   # (type, field, value) -> [(fam, var)]
nolevel = collections.defaultdict(list)
for r in d["axes"]:
    for fld, info in r["defaults"].items():
        key = (r["type"], fld, info["value"])
        if info["survey_axis"] is None:
            nolevel[key].append((r["family"], r["lean_variant"]))
        elif info["level"] is None or info["level"] > 0:
            strong[key].append((r["family"], r["lean_variant"], info["survey_axis"],
                                info["survey_value"], info["level"], info["level0"],
                                info["axis_of_family"]))
lines = ["# Defaulted fields above level 0 (field not recorded by the survey variant)", ""]
for key in sorted(strong):
    lst = strong[key]
    fams = collections.Counter(x[0] for x in lst)
    p = sum(proved[(x[0], x[1])] for x in lst); rs = sum(restricted[(x[0], x[1])] for x in lst)
    ex = lst[0]
    own = collections.Counter(x[6] for x in lst)
    lines.append("- %s.%s = %s  (survey %s=%s, level %s; level 0 = %s; axis of the family in %d/%d): %d variants, "
                 "PROVED rows %d (+%d restricted); families %s" %
                 (key[0], key[1], key[2], ex[2], ex[3], ex[4], ex[5], own[True], len(lst), len(lst), p, rs, dict(fams)))
lines += ["", "# Fields with no survey axis (generator/engine choices)", ""]
for key in sorted(nolevel):
    lst = nolevel[key]
    fams = collections.Counter(x[0] for x in lst)
    p = sum(proved[x] for x in lst)
    lines.append("- %s.%s = %s: %d variants, PROVED rows %d; families %s" %
                 (key[0], key[1], key[2], len(lst), p, dict(fams)))
open(os.path.join(HERE, "defaults.txt"), "w").write("\n".join(lines) + "\n")
print("\n".join(lines))
