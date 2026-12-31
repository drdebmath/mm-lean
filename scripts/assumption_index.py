#!/usr/bin/env python3
"""Resolve each survey assumption key `owner/axis/value` to a verified Lean declaration.

Repair 5 of the formalisation audit of 23 Nov 2026. The `-- atlas:` tags (`catalogue.scan_lean`)
remain the first source. `data/assumption-index.json` adds what the tags cannot say:

- `canonical`: for a key with several tags, which one the index shows (it must be one of the tags);
  for an untagged key, the declaration that states the value in a specialised engine.
- `alternatives`: other declarations of the same value (specialised engines, bridges), shown as such.
- `missing`: the value has no Lean semantics yet; the reason, its evidence and the hub tasks that
  would supply the model or engine.

Every declaration is located by file and fully qualified name (namespaces are read from the file),
never by a search for the first file whose first namespace matches. A key with several tags and no
reviewed choice, or a data entry whose declaration is not in its file, is an error: the index never
picks the first match silently. An untagged key without a data entry is reported as unreviewed.

    python3 scripts/assumption_index.py [--check]   # print the counts; --check fails on any unreviewed key
"""
import functools
import glob
import json
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
LEAN = os.path.dirname(HERE)
DATA = os.path.join(LEAN, "data", "assumption-index.json")
#: the engines' split value manifests (`generate_models.py` reads them): value -> `meaning` module
MANIFESTS = ["graphagent", "graphrobot", "matter", "plane", "search"]

DECL = re.compile(r"^(?:@\[[^\]]*\]\s*)?(?:noncomputable\s+|private\s+|protected\s+|partial\s+)*"
                  r"(def|theorem|lemma|abbrev|structure|inductive|class|instance|opaque|axiom)\s+([^\s:(\[{]+)")
CTOR = re.compile(r"^\s*\|\s*([A-Za-z_][\w']*)")
FIELD = re.compile(r"^\s+([A-Za-z_][\w']*)\s*:")


class IndexError_(ValueError):
    """An ambiguous or stale index entry."""


@functools.lru_cache(maxsize=None)
def declarations(rel, root=LEAN):
    """{qualified name without `MobilityMatters.`: 1-based line} of one Lean file.

    Top-level declarations, the constructors of an inductive and the fields of a structure.
    Namespaces nest; `section` adds no prefix; `end` closes the innermost scope.
    """
    path = os.path.join(root, rel)
    if not os.path.isfile(path):
        return {}
    scopes, out, owner = [], {}, None
    with open(path, encoding="utf-8") as fh:
        text = fh.read()
    for i, line in enumerate(text.split("\n"), 1):
        m = re.match(r"^namespace\s+(\S+)", line)
        if m:
            scopes.append(("ns", m.group(1)))
            owner = None
            continue
        m = re.match(r"^section\b\s*(\S*)", line)
        if m:
            scopes.append(("sec", m.group(1)))
            continue
        if re.match(r"^end\b", line):
            if scopes:
                scopes.pop()
            owner = None
            continue
        prefix = ".".join(n for k, n in scopes if k == "ns")
        prefix = re.sub(r"^MobilityMatters\.?", "", prefix)
        m = DECL.match(line)
        if m:
            name = m.group(2)
            full = name if name.startswith("MobilityMatters.") else (prefix + "." + name if prefix else name)
            full = re.sub(r"^MobilityMatters\.", "", full)
            out.setdefault(full, i)
            owner = full if m.group(1) in ("inductive", "structure", "class") else None
            continue
        if owner and line.strip() and not line.startswith((" ", "\t", "|")) and not line.startswith("--"):
            owner = None
        if owner:
            m = CTOR.match(line) or FIELD.match(line)
            if m and m.group(1) not in ("where", "deriving"):
                out.setdefault(owner + "." + m.group(1), i)
    return out


def locate(decl, rel, root=LEAN):
    """The 1-based line of `decl` in `rel`, or None."""
    return declarations(rel, root).get(decl)


def enclosing(rel, line, root=LEAN):
    """(qualified name, line) of the top-level declaration that starts at or before `line`.

    A tag sits before its declaration (`catalogue.scan_lean` then reports the declaration's line)
    or inside it, e.g. on a match arm (it reports the tag's own line)."""
    best = None
    for name, at in declarations(rel, root).items():
        if at <= line and (best is None or at > best[1]) and not _member(rel, name, root):
            best = (name, at)
    return best


def _member(rel, name, root):
    """A constructor or field: an entry that is not on a declaration-keyword line."""
    return _kinds(rel, root).get(name) is None


@functools.lru_cache(maxsize=None)
def _kinds(rel, root=LEAN):
    path = os.path.join(root, rel)
    lines = []
    if os.path.isfile(path):
        with open(path, encoding="utf-8") as fh:
            lines = fh.read().split("\n")
    by_line = {}
    for i, line in enumerate(lines, 1):
        m = DECL.match(line)
        if m:
            by_line[i] = m.group(1)
    return {name: by_line.get(at) for name, at in declarations(rel, root).items()}


def load(path=DATA):
    if not os.path.isfile(path):
        return {}
    with open(path, encoding="utf-8") as fh:
        data = json.load(fh)
    return {k: v for k, v in data.items() if not k.startswith("_")}


def module_file(module):
    return module.replace(".", "/") + ".lean"


@functools.lru_cache(maxsize=None)
def manifest_meanings(root=LEAN):
    """{key: [(decl, rel, note)]}: the split engines' value modules for each survey key."""
    out = {}
    for name in MANIFESTS:
        path = os.path.join(root, "scripts", f"{name}_assumption_files.json")
        if not os.path.isfile(path):
            continue
        with open(path, encoding="utf-8") as fh:
            d = json.load(fh)
        entries = list(d.get("values") or [])
        for sec in ("topologies", "goals"):
            v = d.get(sec)
            entries += list(v.values()) if isinstance(v, dict) else list(v or [])
        for e in entries:
            pages = list(e.get("pages") or []) + list(e.get("survey") or []) + ([e["page"]] if e.get("page") else [])
            module = e.get("module")
            meaning = e.get("meaning") or ""
            if not module or not meaning:
                continue
            decl = re.sub(r"^MobilityMatters\.", "", meaning)
            for p in pages:
                key = re.sub(r"^site/assumptions/a/|\.html$", "", p).replace("--", "/")
                out.setdefault(key, []).append((decl, module_file(module), f"value module of the split {name} engine"))
    return out


def _loc(decl, rel, root, where):
    line = locate(decl, rel, root)
    if line is None:
        raise IndexError_(f"{where}: `{decl}` is not declared in {rel}")
    return line


def resolve(key, tags, entry=None, root=LEAN):
    """The index entry of one key.

    `tags`: [(name, 'file:line')] of `catalogue.scan_lean`; `entry`: its data entry, if any.
    Returns dict(status, canonical, alternatives, missing) where status is `tagged` (one tag),
    `chosen` (several tags, reviewed choice), `mapped` (untagged, reviewed declaration), `missing`
    (reviewed: no semantics yet) or `unreviewed` (untagged, no data entry); canonical and each
    alternative are dicts (decl, file, line, note, tag_line).
    """
    entry = entry or {}
    tagged = []
    for name, loc in tags:
        rel, tag_line = loc.rsplit(":", 1)
        found = enclosing(rel, int(tag_line), root)
        if found is None:
            raise IndexError_(f"{key}: the tag at {loc} is not in or before a declaration")
        decl, line = found
        tagged.append(dict(decl=decl, file=rel, line=line, tag_line=int(tag_line),
                           note="atlas tag" if line == int(tag_line) else "atlas tag on line %s" % tag_line))
    alternatives = []
    for a in entry.get("alternatives") or []:
        alternatives.append(dict(decl=a["decl"], file=a["file"], line=_loc(a["decl"], a["file"], root, key),
                                 note=a.get("note", ""), tag_line=None))
    canon = entry.get("canonical")
    missing = entry.get("missing")
    if canon and missing:
        raise IndexError_(f"{key}: an entry is either canonical or missing, not both")
    if len(tagged) > 1:
        if not canon:
            raise IndexError_(f"{key}: {len(tagged)} declarations carry the tag and no canonical one is chosen: "
                              + ", ".join(f"{t['decl']} ({t['file']}:{t['tag_line']})" for t in tagged))
        pick = [t for t in tagged if t["decl"] == canon["decl"] and t["file"] == canon["file"]]
        if len(pick) != 1:
            raise IndexError_(f"{key}: the chosen `{canon['decl']}` ({canon['file']}) is not exactly one of its tags")
        chosen = dict(pick[0], note=canon.get("note") or pick[0]["note"])
        others = [t for t in tagged if t is not pick[0]]
        return dict(status="chosen", canonical=chosen, alternatives=others + alternatives, missing=None)
    if len(tagged) == 1:
        if canon and (canon["decl"], canon["file"]) != (tagged[0]["decl"], tagged[0]["file"]):
            raise IndexError_(f"{key}: the entry names `{canon['decl']}` but the only tag is `{tagged[0]['decl']}`")
        if missing:
            raise IndexError_(f"{key}: tagged `{tagged[0]['decl']}` but the entry says missing")
        t = dict(tagged[0], note=(canon or {}).get("note") or tagged[0]["note"])
        return dict(status="tagged", canonical=t, alternatives=alternatives, missing=None)
    if canon:
        c = dict(decl=canon["decl"], file=canon["file"], line=_loc(canon["decl"], canon["file"], root, key),
                 note=canon.get("note", ""), tag_line=None)
        return dict(status="mapped", canonical=c, alternatives=alternatives, missing=None)
    if missing:
        return dict(status="missing", canonical=None, alternatives=alternatives,
                    missing=dict(reason=missing.get("reason", ""), evidence=missing.get("evidence", ""),
                                 tasks=list(missing.get("tasks") or [])))
    return dict(status="unreviewed", canonical=None, alternatives=alternatives, missing=None)


def resolve_all(keys, atlas, data=None, root=LEAN, engines=True):
    """{key: resolved entry} for every key; raises IndexError_ listing every ambiguous or stale entry.

    With `engines`, the split engines' value modules are added as alternatives (when they exist).
    """
    data = load() if data is None else data
    out, errors = {}, []
    for key in keys:
        try:
            r = resolve(key, atlas.get(key, []), data.get(key), root)
        except IndexError_ as e:
            errors.append(str(e))
            continue
        if engines:
            seen = {(a["decl"], a["file"]) for a in r["alternatives"]}
            if r["canonical"]:
                seen.add((r["canonical"]["decl"], r["canonical"]["file"]))
            for decl, rel, note in manifest_meanings(root).get(key, []):
                line = locate(decl, rel, root)
                if line and (decl, rel) not in seen:
                    seen.add((decl, rel))
                    r["alternatives"].append(dict(decl=decl, file=rel, line=line, note=note, tag_line=None))
        out[key] = r
    stale = sorted(set(data) - set(keys))
    if stale:
        errors.append("entries for keys the survey no longer has: " + ", ".join(stale))
    if errors:
        raise IndexError_("assumption index: " + "; ".join(errors))
    return out


def counts(resolved):
    c = {}
    for r in resolved.values():
        c[r["status"]] = c.get(r["status"], 0) + 1
    return c


def survey_keys(data_root=None):
    """Every owner/axis/value of the survey's models and problems (problem files in section folders)."""
    data_root = data_root or os.path.join(os.path.dirname(LEAN), "MobilityMatters", "data")
    keys = []
    for p in sorted(glob.glob(os.path.join(data_root, "models", "*.json"))):
        with open(p, encoding="utf-8") as fh:
            m = json.load(fh)
        keys += [f"{m['id']}/{a['id']}/{v['id']}" for a in m.get("axes", []) for v in a["values"]]
    for p in sorted(glob.glob(os.path.join(data_root, "problems", "**", "*.json"), recursive=True)):
        with open(p, encoding="utf-8") as fh:
            pr = json.load(fh)
        keys += [f"{pr['id']}/{a['id']}/{v['id']}" for a in pr.get("axes") or [] for v in a["values"]]
    return keys


def main(argv=None):
    argv = sys.argv[1:] if argv is None else argv
    sys.path.insert(0, HERE)
    import catalogue
    atlas, _, _ = catalogue.scan_lean()
    keys = survey_keys()
    resolved = resolve_all(keys, atlas)
    c = counts(resolved)
    untagged = sum(1 for k in keys if not atlas.get(k))
    multi = sum(1 for k in keys if len(atlas.get(k, [])) > 1)
    print(f"{len(keys)} keys: {untagged} without a tag, {multi} with several tags; resolved "
          + ", ".join(f"{n} {s}" for s, n in sorted(c.items())))
    if "--check" in argv and c.get("unreviewed"):
        raise SystemExit("unreviewed keys: " + ", ".join(k for k, r in resolved.items() if r["status"] == "unreviewed"))


if __name__ == "__main__":
    main()
