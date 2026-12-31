"""The page kit of the hand-written proof pages (human-proof, crash-colours, hand-lean, the crash
Lean pages, new-result): the shell around a body, the small Markdown of `proof/*.md`, and the
section and paragraph helpers.

Moved out of `build_human_proof.py` and `build_hand_lean.py` on 24 Nov 2026; both re-export it.
"""
import re

import layout
from lean_syntax import CSS as SYNTAX_CSS
from sitelib import esc, mdi


# ---------------------------------------------------------------- the shared page kit
#
# Every page of the site is the shell of `site/layout.py` around a body, and it uses the
# shared stylesheet `site/style.css`.  The rules below are the few that are specific to the
# pages built here. The shared layout loads KaTeX when the body contains mathematics.

EXTRA_CSS = """
.panel{background:var(--bg-elev);border:1px solid var(--line);border-radius:var(--radius);padding:14px 16px;display:grid;gap:8px;margin:0 0 1.2rem}
.step{font-family:var(--mono);font-size:.8rem;color:var(--accent)}
section>header{display:grid;gap:2px;margin-bottom:.8rem}
section>header h2{margin-top:0}
"""


def render(title, body, *, active="lean"):
    """The whole page: the shared shell of `layout.page` around the body of the page."""
    bits = [f"<style>{EXTRA_CSS}</style>", f"<style>{SYNTAX_CSS}</style>"]
    return layout.page(title, body, head_extra="\n".join(bits), active=active)


def inline(s):
    s = mdi(s)
    return re.sub(r"(?<![\"=])(https?://[^\s<]+)", r'<a href="\1">\1</a>', s)


def lists(lines):
    """Nested - and 1. lists, by indentation."""
    out, stack = [], []          # stack of (indent, tag)
    for ln in lines:
        m = re.match(r"(\s*)(-|\d+\.)\s+(.*)", ln)
        if not m:                # continuation of the previous item
            out[-1] = out[-1][:-5] + " " + inline(ln.strip()) + "</li>"
            continue
        ind, tag = len(m.group(1)), ("ol" if m.group(2)[0].isdigit() else "ul")
        while stack and ind < stack[-1][0]:
            out.append(f"</{stack.pop()[1]}></li>")
        num = int(m.group(2)[:-1]) if tag == "ol" else 1
        opener = f"<{tag}" + (f" start=\"{num}\"" if num != 1 else "") + ">"
        if stack and ind > stack[-1][0]:
            out[-1] = out[-1][:-5]
            stack.append((ind, tag)); out.append(opener)
        elif not stack:
            stack.append((ind, tag)); out.append(opener)
        out.append(f"<li>{inline(m.group(3))}</li>")
    while stack:
        t = stack.pop()[1]
        out.append(f"</{t}>" + ("</li>" if stack else ""))
    return "".join(out)


def table(lines):
    rows = [[c.strip() for c in ln.strip().strip("|").split("|")] for ln in lines]
    head, body = rows[0], rows[2:]
    return ("<div class=\"table-wrap\"><table><thead><tr>" + "".join(f"<th>{inline(c)}</th>" for c in head)
            + "</tr></thead><tbody>"
            + "".join("<tr>" + "".join(f"<td>{inline(c)}</td>" for c in r) + "</tr>" for r in body)
            + "</tbody></table></div>")


def convert(text):
    """The small Markdown of human-proof.md to HTML sections."""
    blocks, cur = [], []
    for ln in text.split("\n"):
        if ln.strip() == "":
            if cur: blocks.append(cur); cur = []
        else:
            cur.append(ln)
    if cur: blocks.append(cur)
    html, title, opened = [], "", False
    for b in blocks:
        first = b[0]
        if first.startswith("# "):
            title = first[2:]
        elif first.startswith("## "):
            if opened: html.append("</div></section>")
            elif html: html = ["<section id=\"about\"><div class=\"prose\">"] + html + ["</div></section>"]
            opened = True
            name = first[3:]
            sid = re.sub(r"[^a-z0-9]+", "-", name.lower()).strip("-")
            m = re.match(r"(\d+)\.\s*(.*)", name)
            step, h = (f"§{m.group(1)}", m.group(2)) if m else ("", name)
            html.append(f"<section id=\"{sid}\"><header><div class=\"step\">{step}</div><h2>{inline(h)}</h2></header>"
                        "<div class=\"prose\">")
            html.extend(convert_rest(b[1:]))
        elif first.startswith("### "):
            html.append(f"<h3>{inline(first[4:])}</h3>")
            html.extend(convert_rest(b[1:]))
        else:
            html.extend(convert_rest(b))
    html.append("</div></section>")
    return title, "".join(html)


def convert_rest(b):
    if not b:
        return []
    # a paragraph directly followed by a list: split them
    for i, ln in enumerate(b):
        if i > 0 and re.match(r"\s*(-|\d+\.)\s", ln) and not re.match(r"\s*(-|\d+\.)\s", b[0]) \
                and not b[0].startswith(("|", "$$")):
            return convert_rest(b[:i]) + convert_rest(b[i:])
    if b[0].startswith("|"):
        return [table(b)]
    if re.match(r"\s*(-|\d+\.)\s", b[0]):
        return [lists(b)]
    if b[0].startswith("$$"):
        return ["<div class=\"math\">" + esc("\n".join(b)) + "</div>"]
    return [f"<p>{inline(' '.join(x.strip() for x in b))}</p>"]


def sec(id_, step, title, *parts):
    return (f"<section id=\"{id_}\"><header><div class=\"step\">{step}</div><h2>{title}</h2></header>"
            + "".join(parts) + "</section>")


def p(*xs):
    return "<div class=\"prose\">" + "".join(f"<p>{x}</p>" for x in xs) + "</div>"


def ul(*xs):
    return "<div class=\"prose\"><ul>" + "".join(f"<li>{x}</li>" for x in xs) + "</ul></div>"
