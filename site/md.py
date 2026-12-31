#!/usr/bin/env python3
"""A small Markdown-to-HTML converter for the reports in Lean/proof.

The reports use a small subset of Markdown: headings, paragraphs, nested lists, tables,
block quotes, display math, fenced code and horizontal rules.  Inline markup (`**bold**`,
`*italic*`, `code`, `$math$`, links) is handled by `mdi` of `sitelib`, so the
maths is left for KaTeX and the text is escaped.

    import md
    title, html = md.convert(open("proof/grid-two-robots.md").read())
"""
import html as _html
import re

from sitelib import INLINE_TOKENS, mdi

# ---------------------------------------------------------------- blocks


def _blocks(text):
    """The text as a list of (kind, payload) blocks."""
    out, cur = [], []
    lines = text.split("\n")
    i, n = 0, len(lines)
    while i < n:
        ln = lines[i]
        if ln.startswith("```"):
            j, code = i + 1, []
            while j < n and not lines[j].startswith("```"):
                code.append(lines[j])
                j += 1
            if cur:
                out.append(("para", cur))
                cur = []
            out.append(("code", (ln[3:].strip(), code)))
            i = j + 1
            continue
        if ln.startswith(("$$", r"\[")):
            close = "$$" if ln.startswith("$$") else r"\]"
            for j in range(i, n):
                end = lines[j].find(close, 2 if j == i else 0)
                if end == -1:
                    # Leave an unclosed block intact for the usual paragraph renderer.
                    if j > i and lines[j].startswith(("# ", "## ", "```")):
                        break
                    continue
                end += len(close)
                if cur:
                    out.append(("para", cur))
                    cur = []
                out.append(("math", lines[i:j] + [lines[j][:end]]))
                rest = lines[j][end:].strip()
                if rest:
                    lines[j] = rest
                i = j if rest else j + 1
                break
            else:
                end = -1
            if end >= 0:
                continue
        if ln.strip() == "":
            if cur:
                out.append(("para", cur))
                cur = []
            i += 1
            continue
        cur.append(ln)
        i += 1
    if cur:
        out.append(("para", cur))
    return out


# ---------------------------------------------------------------- pieces

_ITEM = re.compile(r"^(\s*)([-*+]|\d+[.)])\s+(.*)$")
_CONT = re.compile(r"^(\s+)\S")


def _close_list(stack):
    """Close the innermost list of the stack.

    A list that is nested inside an item of another list also closes that item, whose
    `</li>` was dropped when the nested list was opened.  The outermost list closes
    nothing else.
    """
    _, tag = stack.pop()
    return f"</{tag}>" + ("</li>" if stack else "")


def _list(lines):
    """A (possibly nested) list."""
    joined = []                  # an item with its continuation lines, so that bold text and
    for ln in lines:             # formulas may run over a line break
        if joined and not _ITEM.match(ln) and _CONT.match(ln):
            joined[-1] += " " + ln.strip()
        else:
            joined.append(ln)
    lines = joined
    out, stack = [], []          # stack of (indent, tag)
    for ln in lines:
        m = _ITEM.match(ln)
        if m:
            ind, tag, text = len(m.group(1)), ("ol" if m.group(2)[0].isdigit() else "ul"), m.group(3)
        elif _CONT.match(ln) and out:
            text = ln.strip()
            m = None
        else:
            continue
        if m is None:                       # a continuation line: glue it to the last item
            item = out[-1]
            if item.endswith("</li>"):
                out[-1] = item[:-5] + " " + mdi(text) + "</li>"
            else:                           # the item is still open: it holds a nested list
                out[-1] = item + " " + mdi(text)
            continue
        while stack and ind < stack[-1][0]:
            out.append(_close_list(stack))
        num = int(m.group(2)[:-1]) if tag == "ol" else 1
        if stack and ind > stack[-1][0]:
            out[-1] = out[-1][:-5]
            stack.append((ind, tag))
            out.append(f"<{tag}" + (f' start="{num}"' if num != 1 else "") + ">")
        elif not stack:
            stack.append((ind, tag))
            out.append(f"<{tag}" + (f' start="{num}"' if num != 1 else "") + ">")
        out.append(f"<li>{mdi(text)}</li>")
    while stack:
        out.append(_close_list(stack))
    return "".join(out)


def _table(rows):
    """A table; the second row is the alignment row and is dropped."""
    def row_cells(row):
        row = row.strip().removeprefix("|").removesuffix("|")
        skip = iter(INLINE_TOKENS.finditer(row))
        span = next(skip, None)
        start = 0
        for delimiter in re.finditer(r"(?<!\\)\|", row):
            pos = delimiter.start()
            while span and span.end() <= pos:
                span = next(skip, None)
            if span and span.start() <= pos:
                continue
            yield row[start:pos].strip()
            start = pos + 1
        yield row[start:].strip()

    cells = [list(row_cells(r)) for r in rows]
    head, body = cells[0], cells[2:]
    return ("<div class=\"table-wrap\"><table><thead><tr>"
            + "".join(f"<th>{mdi(c)}</th>" for c in head)
            + "</tr></thead><tbody>"
            + "".join("<tr>" + "".join(f"<td>{mdi(c)}</td>" for c in r) + "</tr>" for r in body)
            + "</tbody></table></div>")


def _para(lines):
    return "<p>" + mdi(" ".join(x.strip() for x in lines)) + "</p>"


def _quote(lines):
    """A quoted block: consecutive lines form one paragraph, blank lines separate them."""
    paras, cur = [], []
    for l in lines:
        if l.strip():
            cur.append(l.strip())
        elif cur:
            paras.append(cur)
            cur = []
    if cur:
        paras.append(cur)
    return "<blockquote>" + "".join(_para(p) for p in paras) + "</blockquote>"


def _code(lang, lines):
    cls = f' class="language-{_html.escape(lang)}"' if lang else ""
    return f"<pre><code{cls}>{_html.escape(chr(10).join(lines), quote=False)}</code></pre>"


def _math(lines):
    return '<div class="math">' + _html.escape("\n".join(lines), quote=False) + "</div>"


def _render(blocks):
    """The blocks as HTML, with `##` and `###` as sections of the page."""
    out, i = [], 0
    n = len(blocks)
    while i < n:
        kind, payload = blocks[i]
        if kind == "code":
            out.append(_code(*payload))
            i += 1
            continue
        if kind == "math":
            out.append(_math(payload))
            i += 1
            continue
        lines = payload
        first = lines[0]
        if first.startswith("#"):
            level = len(first) - len(first.lstrip("#"))
            title = first[level:].strip()
            sid = re.sub(r"[^a-z0-9]+", "-", title.lower()).strip("-")
            if level == 1:
                out.append(f"<h1>{mdi(title)}</h1>")
            elif level == 2:
                out.append(f"<section id=\"{sid}\"><header><h2>{mdi(title)}</h2></header><div class=\"prose\">")
            elif level == 3:
                out.append(f"<h3>{mdi(title)}</h3>")
            else:
                out.append(f"<h4>{mdi(title)}</h4>")
            i += 1
            continue
        if first.startswith("|"):
            rows = []
            while i < n and blocks[i][0] == "para" and blocks[i][1] and blocks[i][1][0].startswith("|"):
                rows.extend(blocks[i][1])
                i += 1
            out.append(_table(rows))
            continue
        if _ITEM.match(first):
            rows = []
            while i < n and blocks[i][0] == "para" and blocks[i][1] and (
                    _ITEM.match(blocks[i][1][0]) or _CONT.match(blocks[i][1][0])):
                rows.extend(blocks[i][1])
                i += 1
            out.append(_list(rows))
            continue
        if first.startswith(">"):
            rows = []
            while i < n and blocks[i][0] == "para" and blocks[i][1] and blocks[i][1][0].startswith(">"):
                rows.extend(l[1:].strip() for l in blocks[i][1])
                i += 1
            out.append(_quote(rows))
            continue
        if re.fullmatch(r"(-{3,}|\*{3,}|_{3,})", first.strip()):
            out.append("<hr>")
            i += 1
            continue
        out.append(_para(lines))
        i += 1
    return out


def convert(text, title_from=None):
    """The Markdown as (title, HTML).  `##` sections become `<section>`s of the page."""
    blocks = _blocks(text)
    title = ""
    if blocks and blocks[0][0] == "para" and blocks[0][1][0].startswith("# "):
        title = blocks[0][1][0][2:].strip()
        blocks = blocks[1:]
    out, open_section = [], False
    for item in _render(blocks):
        if item.startswith("<section id="):
            if open_section:
                out.append("</div></section>")
            open_section = True
        out.append(item)
    if open_section:
        out.append("</div></section>")
    if title_from:
        title = title_from
    return title, "".join(out)


def sections(text):
    """The `##` headings of the text, as (id, title) pairs."""
    out = []
    for kind, payload in _blocks(text):
        if kind == "para" and payload[0].startswith("## "):
            t = payload[0][3:].strip()
            out.append((re.sub(r"[^a-z0-9]+", "-", t.lower()).strip("-"), t))
    return out
