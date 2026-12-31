#!/usr/bin/env python3
"""The page "What changed" (`changes.html`): the work that entered the library, by date.

Read from `site/results_src/accepted.json`, the record of the pieces of work accepted into the
library (each was built by Lean and accepted by the author).  One section per day, newest first,
with the number of results proved, refuted and corrected, and the titles, each linked to the
page of its problem family.  The page says nothing of how the work was organised.
"""
import collections
import datetime
import html
import json
import pathlib
import re

import layout
from sitelib import mdi

HERE = pathlib.Path(__file__).resolve().parent
esc = html.escape

STATE_LABEL = {"proved": "proved", "refuted": "refuted", "partial": "partly proved",
               "restricted": "proved with a restriction", "stated": "supporting work"}
STATE_BADGE = {"proved": "proved", "refuted": "open", "partial": "partial", "restricted": "partial",
               "stated": "withdrawn"}

#: Words of the working process that a public page does not carry (the same rule as the results
#: pages, `build_results.PROCESS`): a title that still uses one after `scrub` is counted, not shown.
PROCESS = re.compile(
    r"\bhub\b|coordinator|\bsub-?task|\bsubmi(?:t|ss)|resubmi|#\d|\bparked\b|\bbrief\b|\blanes?\b|"
    r"\bPASSED\b|\bFAILED\b|check_closure|closure \d|tracker text|\breview(?:er|ed)?\b|\bslot\b|"
    r"\bqueue\b|\bticket\b|\bstub\b|\bstubs\b|\bruling\b|\bpatch\b|acceptance|\baccepted\b|\btasks?\b",
    re.I)


def scrub(t):
    t = re.sub(r"^(?:hub )?task \d+[:,.]?\s*", "", t or "", flags=re.I)
    t = re.sub(r"\s*\((?:[^()]*?)(?:#\d|\bhub\b|\bsub-?task|coordinator|follow-ups? of)[^()]*\)", "", t,
               flags=re.I)
    t = re.sub(r",?\s*(?:a |the )?(?:sub-?task|follow-ups?|part \w+|resubmission)\s+of\s+(?:the )?(?:hub )?"
               r"(?:tasks? )?#?\d+(?:\s*(?:and|,)\s*#?\d+)*", "", t, flags=re.I)
    t = re.sub(r"\s*\b(?:by |since |in )?(?:hub )?(?:sub)?tasks? #?\d+(?:\s*(?:and|,)\s*#?\d+)*", "", t,
               flags=re.I)
    t = re.sub(r"\s*#\d+\b", "", t)
    return re.sub(r"\s+([,.;:])", r"\1", t).strip()


def rows():
    try:
        data = json.loads((HERE / "results_src" / "accepted.json").read_text())
    except (OSError, ValueError):
        return []
    out = []
    for r in data:
        try:
            day = datetime.datetime.strptime(r.get("accepted", ""), "%d %b %Y").date()
        except ValueError:
            continue
        out.append((day, r))
    return out


def family_link(fam):
    if fam and (HERE / "results" / f"family-{fam}.html").is_file():
        return f'<a href="results/family-{esc(fam)}.html"><code>{esc(fam)}</code></a>'
    return f"<code>{esc(fam)}</code>" if fam else ""


def main():
    by_day = collections.defaultdict(list)
    for day, r in rows():
        by_day[day].append(r)
    days = sorted(by_day, reverse=True)
    total = sum(len(v) for v in by_day.values())
    months = collections.Counter()
    for d in days:
        months[(d.year, d.month)] += len(by_day[d])
    month_cells = "".join(
        f"<tr><td>{datetime.date(y, m, 1):%B %Y}</td><td class=\"num\">{n}</td></tr>"
        for (y, m), n in sorted(months.items(), reverse=True))
    sections = []
    for i, d in enumerate(days):
        items = by_day[d]
        states = collections.Counter((r.get("state") or "").strip() or "other" for r in items)
        summary = ", ".join(f"{n} {STATE_LABEL.get(s, s)}" for s, n in states.most_common())
        lis, hidden = [], 0
        for r in sorted(items, key=lambda r: (r.get("family") or "", r.get("title") or "")):
            title = scrub(r.get("title") or "")
            if not title or PROCESS.search(title):
                hidden += 1
                continue
            st = (r.get("state") or "").strip()
            badge = (f'<span class="badge {STATE_BADGE.get(st, "")}">{esc(STATE_LABEL.get(st, st))}</span> '
                     if st else "")
            fam = family_link(r.get("family"))
            lis.append(f"<li>{badge}{mdi(title)}"
                       + (f' <span class="muted">· {fam}</span>' if fam else "") + "</li>")
        if hidden:
            lis.append(f'<li class="muted">and {hidden} piece{"s" if hidden != 1 else ""} of maintenance '
                       "(corrections of comments and records)</li>")
        opened = " open" if i < 2 else ""
        sections.append(
            f'<details class="change-day" id="d-{d.isoformat()}"{opened}><summary><b>{d.day} {d:%B %Y}</b> '
            f'<span class="muted">· {len(items)} piece{"s" if len(items) != 1 else ""} of work: {esc(summary)}</span>'
            f'</summary><ul>{"".join(lis)}</ul></details>')
    first = f"{days[-1].day} {days[-1]:%B %Y}" if days else ""
    body = f"""<nav class="crumbs"><a href="index.html">Home</a><span>/</span><span>What changed</span></nav>
<header><div class="eyebrow">Mobility Matters · about</div><h1>What changed</h1>
<p class="lede">The work that entered the library, by date, newest first: {total} pieces of work
on {len(days)} days since {first}. Each was built by Lean and accepted by the author. A title says
what the work shows; the page of its family says where it stands in the survey.</p></header>
<h2>By month</h2>
<table><thead><tr><th>Month</th><th>Pieces of work</th></tr></thead><tbody>{month_cells}</tbody></table>
<h2>By day</h2>
{''.join(sections)}
<style>.change-day{{border-top:1px solid var(--line);padding:.5rem 0}}
.change-day summary{{cursor:pointer}}.change-day ul{{margin:.5rem 0 .5rem 1.2rem;padding:0}}
.change-day li{{margin:.3rem 0}}</style>
"""
    (HERE / "changes.html").write_text(layout.page("What changed", body, active=""), encoding="utf-8")
    print(f"changes.html: {total} pieces of work on {len(days)} days")


if __name__ == "__main__":
    main()
