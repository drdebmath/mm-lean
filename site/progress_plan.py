"""Read the plan of the current focus model for the progress page.

The plan is a hand-written Markdown file (`docs/graph-agents-plan-2026-11-01.md`). This module
parses the parts the page shows: the defects `D1.`–`D5.` of section 1 and the phases
`**Phase A: ...**`–`**Phase D: ...**` of section 2 with their numbered steps.

What the parser trusts in the file:
* a defect's status tag, written `**[REPAIRED 1 Nov]**` (or `[DONE ...]`, `[FIXED ...]`,
  `[IN PROGRESS ...]`) right after `D<n>.`;
* a step is done when its own text says `DONE`, or when the phase's header line names it in a
  `B1, B2, B5 DONE` clause; `DONE ... for <cases>` marks it as done for some cases only.

A defect without a tag falls back on `DEFECT_STATUS` below, which is hand-maintained: keep it in
step with the plan file (it records what the plan file says only in prose, e.g. that the memory
measure of D2 was decided on 2 November and is being implemented).
"""
import re

PLAN_FILE = "docs/graph-agents-plan-2026-11-01.md"

#: Hand-maintained statuses of the defects whose paragraph carries no `[...]` tag.
#: kind is one of "done", "wip", "open"; a tag in the plan file overrides this.
DEFECT_STATUS = {
    "D1": ("done", "repaired 1 Nov"),
    "D2": ("wip", "being implemented: memory measure decided 2 Nov (per-instance usage)"),
    # (D2 is tagged [IMPLEMENTED 2 Nov] in the plan file since 2 Nov; the tag wins.)
    "D3": ("open", ""),
    "D4": ("open", "analysed 2 Nov (Phase C, step 2): with free read-only labels the "
                   "Ω(log k) row of the generated model is a research question"),
    "D5": ("open", "blocks the async and fault time rows of Phase C, step 1"),
}

#: Short titles used when the plan file cannot be parsed at all.
FALLBACK_TITLES = {
    "D1": "NeedsOmega had no additive constant and no admitted witness",
    "D2": "Memory of uniform agents is a constant of the program",
    "D3": "Invalid ports teleport",
    "D4": "Label not counted in memory",
    "D5": "The time measure is 0 without a uniform bound",
}


def _tag_kind(tag):
    t = tag.upper()
    if any(w in t for w in ("REPAIRED", "DONE", "FIXED", "CLOSED", "IMPLEMENTED")):
        return "done"
    if any(w in t for w in ("PROGRESS", "BEING", "STARTED", "PARTLY")):
        return "wip"
    return "open"


def _section(text, number):
    """The body of `## <number>. ...` up to the next `## `."""
    m = re.search(r"^## " + re.escape(str(number)) + r"\..*?$(.*?)(?=^## |\Z)", text, re.M | re.S)
    return m.group(1) if m else ""


def parse_defects(text):
    """Every paragraph that starts with `D<n>.` at the start of a line, anywhere in the file
    (new defects are sometimes added next to the phase they block). A paragraph ends at a
    blank line."""
    out, seen = [], set()
    for m in re.finditer(r"^D(\d+)\.\s+(.*?)(?=\n\s*\n|\Z)", text, re.M | re.S):
        did, para = "D" + m.group(1), m.group(2).strip()
        if did in seen:
            continue
        seen.add(did)
        tag = re.match(r"\*\*\[([^\]]+)\]\*\*\s*", para)
        rest = para[tag.end():] if tag else para
        tm = re.match(r"\*\*(.+?)\*\*", rest, re.S)
        title = " ".join((tm.group(1) if tm else rest.split(".", 1)[0]).split()).rstrip(".")
        if tag:
            kind, note = _tag_kind(tag.group(1)), " ".join(tag.group(1).split())
        else:
            kind, note = DEFECT_STATUS.get(did, ("open", ""))
        fix = re.search(r"\*(Repair|Action):\*\s*(.*?)(?:(?<=[^.])\.(?=\s|$)|\Z)", rest, re.S)
        out.append({"id": did, "title": title, "kind": kind, "note": note,
                    "fix": (fix.group(1) + ": " + " ".join(fix.group(2).split()) + ".") if fix else "",
                    "tagged": bool(tag)})
    return sorted(out, key=lambda d: int(d["id"][1:]))


def _step_kind(textline, code, header_done):
    if code in header_done:
        return "done"
    m = re.search(r"\bDONE\b(.{0,24})", textline)
    if m:
        if re.match(r"[^.;]*\bfor\b", m.group(1)):
            return "partly"
        # "DONE ...; non-vacuity needs ..." : the statement is proved, a solver is still missing
        if re.search(r"non-?vacuity\s+(?:needs|pending|is pending)", textline, re.I):
            return "partly"
        return "done"
    return "open"


def parse_phases(text, defects=()):
    body = _section(text, 2)
    heads = list(re.finditer(r"^\*\*Phase ([A-Z]): (.+?)\*\*(.*)$", body, re.M))
    dkind = {d["id"]: d["kind"] for d in defects}
    dtitle = {d["id"]: d["title"] for d in defects}
    out = []
    for i, h in enumerate(heads):
        letter, title, after = h.group(1), h.group(2).strip(), h.group(3)
        end = heads[i + 1].start() if i + 1 < len(heads) else len(body)
        block = body[h.end():end]
        first = re.search(r"^\d+\.\s", block, re.M)
        header = after + "\n" + (block[:first.start()] if first else block)
        header_done = set()
        for clause in re.finditer(r"((?:\b" + letter + r"\d+\b(?:\s*,\s*|\s+and\s+|\s+)?)+)[^;.]*?\bDONE\b",
                                  header):
            header_done.update(re.findall(letter + r"\d+", clause.group(1)))
        steps = []
        for sm in re.finditer(r"^(\d+)\.\s+(.*?)(?=^\d+\.\s|^\*\*|\n\s*\n|\Z)", block, re.M | re.S):
            n = int(sm.group(1))
            item = " ".join(l.strip() for l in sm.group(2).strip().splitlines())
            code = f"{letter}{n}"
            steps.append({"code": code, "n": n, "text": item,
                          "kind": _step_kind(item, code, header_done)})
        # a phase made of defects (Phase A: model repairs (D1–D3))
        rng = re.search(r"\(D(\d+)\s*[–-]\s*D(\d+)\)", title)
        if not steps and rng:
            for k in range(int(rng.group(1)), int(rng.group(2)) + 1):
                did = f"D{k}"
                steps.append({"code": did, "n": k, "text": dtitle.get(did, "defect " + did),
                              "kind": {"done": "done", "wip": "partly"}.get(dkind.get(did), "open"),
                              "defect": True})
        kinds = [s["kind"] for s in steps]
        if kinds and all(k == "done" for k in kinds):
            kind = "done"
        elif any(k in ("done", "partly") for k in kinds) or (
                rng and any(dkind.get(f"D{k}") == "wip"
                            for k in range(int(rng.group(1)), int(rng.group(2)) + 1))):
            kind = "wip"
        else:
            kind = "open"
        intro = " ".join(header.split())
        out.append({"letter": letter, "title": title, "intro": intro.strip(" —-"),
                    "steps": steps, "kind": kind})
    return out


def parse_plan(text):
    defects = parse_defects(text)
    phases = parse_phases(text, defects)
    ok = bool(defects) and bool(phases)
    if not defects:
        defects = [{"id": d, "title": FALLBACK_TITLES[d], "kind": k, "note": n, "fix": "", "tagged": False}
                   for d, (k, n) in DEFECT_STATUS.items()]
    return {"defects": defects, "phases": phases, "parsed": ok}


def latest_log_entry(text):
    """The title of the last `## ` section of the progress log."""
    heads = re.findall(r"^## (.+)$", text, re.M)
    return heads[-1].strip() if heads else ""
