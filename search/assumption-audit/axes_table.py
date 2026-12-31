"""Assumption audit (12 Nov 2026): parse generated `axes_<variant>` definitions from
the survey model modules, the survey's recorded assumptions of each variant
(pinned data), and the row classes of the trackers; write JSON + text tables.

Inputs are read-only. It imports scripts/generate_models.py for tables and
site/build_progress.py for `family_rows`.

    .venv/bin/python search/assumption-audit/axes_table.py
"""
import glob, json, os, re, sys, collections

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
sys.path.insert(0, os.path.join(ROOT, "scripts"))
sys.path.insert(0, os.path.join(ROOT, "site"))
import generate_models as G  # noqa: E402
PIN = os.path.join(ROOT, "ownscratch", "pinned", "data")
G.DATA = PIN
from claims_source import claims_text  # noqa: E402
from formalize import variant_name  # noqa: E402
import build_progress as B  # noqa: E402

# ---------------------------------------------------------------- survey data
problems = {}
for f in glob.glob(os.path.join(PIN, "problems", "*", "*.json")):
    d = json.load(open(f))
    problems[d["id"]] = d
models = {}
for f in glob.glob(os.path.join(PIN, "models", "*.json")):
    d = json.load(open(f))
    models[d["id"]] = {a["id"]: {v["id"]: v.get("level") for v in a.get("values", [])}
                       for a in d["axes"]}


GLOBAL_LEVELS = {}
for _m in models.values():
    for _a, _v in _m.items():
        GLOBAL_LEVELS.setdefault(_a, _v)
for _p in problems.values():
    for _a in _p.get("axes") or []:
        if isinstance(_a, dict):
            GLOBAL_LEVELS.setdefault(_a["id"], {v["id"]: v.get("level") for v in _a.get("values", [])})


def axis_levels(fam):
    """survey axis -> {value: level}: family axes over model axes over any family's axis of
    the same name (the latter marked by the caller as borrowed)."""
    p = problems[fam]
    out = dict(GLOBAL_LEVELS)
    out.update(models[p["model"]])
    for a in p.get("axes") or []:
        if isinstance(a, dict):
            out[a["id"]] = {v["id"]: v.get("level") for v in a.get("values", [])}
    return out


# ---------------------------------------------------------------- families -> dir/assembler
fam_info = {f["id"]: f for f in G.FAMILIES}
dir_to_fam = {}
for f in G.FAMILIES:
    dir_to_fam.setdefault(f["dir"], []).append(f["id"])


def axes_table_of(fam):
    asm = fam_info[fam]["assembler"]
    t = G.ASSEMBLERS[asm]["axes"]
    if asm == "graphrobots":
        t = t[fam]
    return asm, t


# ---------------------------------------------------------------- parse Models.lean
AXES_RE = re.compile(r"^def (axes_\w+) : (\w+) where\n((?:  .*\n)+)", re.M)
FIELD_RE = re.compile(r"^  (\w+) := (.*)$")

rows = []
for umbrella in sorted(glob.glob(os.path.join(ROOT, "MobilityMatters", "Survey", "*", "Models.lean"))):
    d = os.path.basename(os.path.dirname(umbrella))
    umbrella_text = open(umbrella).read()
    m = re.search(r"variants of the family `([\w-]+)`", umbrella_text)
    fam = m.group(1) if m else None
    variant_modules = sorted(glob.glob(os.path.join(os.path.splitext(umbrella)[0], "*.lean")))
    for path in [umbrella] + variant_modules:
        text = umbrella_text if path == umbrella else open(path).read()
        for m in AXES_RE.finditer(text):
            name, typ, body = m.groups()
            fields = {}
            for line in body.splitlines():
                fm = FIELD_RE.match(line)
                if fm:
                    fields[fm.group(1)] = fm.group(2).strip()
            lean_var = name[len("axes_"):]
            lineno = text[:m.start()].count("\n") + 1
            rows.append(dict(dir=d, family=fam, lean_variant=lean_var, type=typ, fields=fields,
                             file=os.path.relpath(path, ROOT), line=lineno))

# builder of each model_<v> that uses axes_<v>
for r in rows:
    text = open(os.path.join(ROOT, r["file"])).read()
    axes_name = r"\baxes_" + re.escape(r["lean_variant"]) + r"\b"
    bl = []
    for mm in re.finditer(r"def (model_\w+)\b(.*?)(?=\n\n|\n/--|\ndef |\ntheorem )", text, re.S):
        body = mm.group(2)
        if re.search(axes_name, body) or mm.group(1) == "model_" + r["lean_variant"]:
            builder = re.search(r":=\s*\(?([\w.]+)", body)
            bl.append((mm.group(1), builder.group(1) if builder else "?"))
    r["models"] = bl

# ---------------------------------------------------------------- recorded vs default
survey_var = {}
for fam, p in problems.items():
    for v in p["variants"]:
        survey_var[(fam, variant_name(v))] = v

out = []
for r in rows:
    fam = r["family"]
    v = survey_var.get((fam, r["lean_variant"]))
    r["survey_id"] = v["id"] if v else None
    rec = (v or {}).get("assumptions", {}) or {}
    r["recorded"] = rec
    asm, t = axes_table_of(fam)
    r["assembler"] = asm
    field_of = {sax: fld for sax, (fld, _vals) in t.items()}
    lean_of = {sax: vals for sax, (fld, vals) in t.items()}
    levels = axis_levels(fam)
    recorded_fields = {}
    for sax, sval in rec.items():
        if sax in field_of:
            recorded_fields[field_of[sax]] = (sax, sval)
    r["recorded_fields"] = recorded_fields
    # default fields: every field not recorded; with the survey axis (if any) and level info
    inv = {fld: sax for sax, (fld, _v) in t.items()}
    defaults = {}
    for fld, val in r["fields"].items():
        if fld in recorded_fields:
            continue
        sax = inv.get(fld)
        sval = None
        if sax:
            for k, lv in lean_of[sax].items():
                if lv == val:
                    sval = k
        lvl = levels.get(sax, {}) if sax else {}
        lev = lvl.get(sval) if sval else None
        l0 = [k for k, l in lvl.items() if l == 0]
        own = sax in models[problems[fam]["model"]] or any(
            isinstance(a, dict) and a["id"] == sax for a in problems[fam].get("axes") or [])
        defaults[fld] = dict(value=val, survey_axis=sax, survey_value=sval, level=lev,
                             level0=l0, axis_of_family=own)
    r["defaults"] = defaults
    out.append(r)

# ---------------------------------------------------------------- rows (obligations)
CLAIM_VARIANT_RE = re.compile(r"^def ((?:obligation|open)_\w+) [^\n]*?(?:\n[ \t]+[^\n]*?)*?"
                              r"\(hassumptions : M\.assumptions = assumptions_(\w+)\)", re.M)
obl_variant = {}
for ns, body in re.findall(r"^namespace (?!Claims$)(\w+)\n(.*?)^end \1$", claims_text(ROOT), re.M | re.S):
    for name, variant in CLAIM_VARIANT_RE.findall(body):
        obl_variant[(ns, name)] = variant

row_classes = {}
for fam in problems:
    ns = fam.replace("-", "_")
    for name, cls in B.family_rows(fam).items():
        row_classes[(fam, name)] = (cls, obl_variant.get((ns, name)))

json.dump(dict(axes=out, rows={"%s/%s" % k: v for k, v in row_classes.items()}),
          open(os.path.join(HERE, "axes.json"), "w"), indent=1, sort_keys=True)

# ---------------------------------------------------------------- summary prints
cnt = collections.Counter(r["type"] for r in out)
print("axes defs:", len(out), dict(cnt))
print("unmatched survey variant:", [(r["family"], r["lean_variant"]) for r in out if not r["survey_id"]])
cls_cnt = collections.Counter(c for c, _ in row_classes.values())
print("row classes:", dict(cls_cnt))
# values per type/field
vals = collections.defaultdict(collections.Counter)
for r in out:
    for f, v in r["fields"].items():
        vals[(r["type"], f)][v] += 1
with open(os.path.join(HERE, "values.txt"), "w") as fh:
    for (t, f), c in sorted(vals.items()):
        fh.write("%s.%s: %s\n" % (t, f, dict(c)))
print("wrote values.txt, axes.json")
