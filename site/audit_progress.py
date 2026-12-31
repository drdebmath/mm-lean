"""The audit of the survey's records against their sources, from the Lean hub's work inventory.

Each survey record has one `source-contract-audit` item in the hub's `work_inventory` (synced from
data/work-registry.json by the hub's inventory.py). Its state here comes from the hub task that covers
it: the task the item links to, or else the accepted or submitted family audit that owns the variant's
generated claims or model file (the registry does not mark items done when an audit is accepted).
Read-only; without the hub database the page shows no audit panel.
"""
import collections
import json
import os
import re
import sqlite3
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
HUB_DB = os.environ.get("LEAN_HUB_DB", str(ROOT.parent / "lean-hub" / "hub.db"))

#: (key, label, CSS class), in bar order
STATES = [
    ("accepted", "audited and accepted", "au-accepted"),
    ("submitted", "audit submitted, not accepted yet", "au-submitted"),
    ("progress", "audit in progress", "au-progress"),
    ("queued", "audit task on the board, not started", "au-queued"),
    ("none", "no audit task yet", "au-none"),
]


def camel(s):
    return "".join(p[:1].upper() + p[1:] for p in re.split(r"[-_]", s) if p)


# The generator's escaping of names (formalize.ident / variant_file / family_file; the hub's
# inventory.variant_paths, repair 1 of the formalisation audit, 23 Nov 2026): a variant id such as
# `opaque` (a Lean keyword) is the file `VOpaque.lean`, which the plain camel join missed.
_LEAN_KEYWORDS = {"opaque", "def", "theorem", "lemma", "fun", "let", "have", "show", "from", "at", "by",
                  "do", "then", "else", "if", "match", "with", "end", "namespace", "section", "open",
                  "variable", "structure", "class", "instance", "where", "import", "in", "abbrev",
                  "inductive", "axiom", "example", "universe", "local", "private", "protected", "partial",
                  "unsafe", "mutual", "deriving", "set_option", "attribute", "macro", "syntax", "notation"}


def _ident(s):
    s = re.sub(r"_+", "_", re.sub(r"[^A-Za-z0-9_]", "_", s)).strip("_") or "x"
    return "v_" + s if s in _LEAN_KEYWORDS or s[0].isdigit() else s


def _variant_file(var):
    return "".join(w[:1].upper() + w[1:] for w in _ident(var).split("_"))


def _family_file(fam):
    return "".join(w.capitalize() for w in re.split(r"[-_]", fam))


def variant_files(fam, var):
    """The generated claims file and model file(s) of a variant, named as the generators name them;
    the model's family directory is found on disk (the FAMILIES table of generate_models.py may
    rename it), with the plain camel join kept as a fallback."""
    v = _variant_file(var)
    out = [f"MobilityMatters/Formalization/Claims/{_family_file(fam)}/{v}.lean"]
    survey = ROOT / "MobilityMatters" / "Survey"
    dirs = [d.name for d in survey.iterdir() if (d / "Models" / f"{v}.lean").exists()] if survey.is_dir() else []
    pick = [d for d in dirs if d.lower() == _family_file(fam).lower()] or dirs[:1] or [_family_file(fam)]
    out.append(f"MobilityMatters/Survey/{pick[0]}/Models/{v}.lean")
    d0, v0 = camel(fam), camel(var)
    for f in (f"MobilityMatters/Formalization/Claims/{d0}/{v0}.lean", f"MobilityMatters/Survey/{d0}/Models/{v0}.lean"):
        if f not in out:
            out.append(f)
    return out


def _state(row):
    status, accepted = row
    if status == "done":
        return "accepted" if accepted else "submitted"
    if status == "claimed":
        return "progress"
    if status in ("open", "ready", "planned", "waiting", "blocked"):
        return "queued"
    return None                     # cancelled


def records():
    """[(family, variant, state)] for every survey record, or None without the hub database."""
    if not os.path.exists(HUB_DB):
        return None
    try:
        db = sqlite3.connect(f"file:{HUB_DB}?mode=ro", uri=True, timeout=10)
        tasks = {i: (s, a is not None) for i, s, a in db.execute("select id, status, accepted_at from tasks")}
        by_file = {}
        for i, files in db.execute("select id, files from tasks where title like 'Audit (%' and status != 'cancelled'"):
            for f in json.loads(files):
                old = by_file.get(f)
                rank = {"accepted": 4, "submitted": 3, "progress": 2, "queued": 1}
                if old is None or rank.get(_state(tasks[i]), 0) > rank.get(_state(tasks[old]), 0):
                    by_file[f] = i
        out = []
        for fam, var, hub in db.execute("select family, variant, hub_tasks from work_inventory "
                                        "where kind='source-contract-audit'"):
            ids = [x if isinstance(x, int) else (x or {}).get("id") for x in json.loads(hub or "[]")]
            states = [_state(tasks[i]) for i in ids if i in tasks]
            for f in variant_files(fam, var):
                if f in by_file:
                    states.append(_state(tasks[by_file[f]]))
            order = [k for k, *_ in STATES]
            states = [s for s in states if s]
            out.append((fam, var, min(states, key=order.index) if states else "none"))
        db.close()
        return out
    except (sqlite3.Error, ValueError, KeyError):
        return None


def totals(recs):
    c = collections.Counter(s for _, _, s in recs)
    c["records"] = len(recs)
    return c
