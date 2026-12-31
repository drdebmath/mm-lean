"""A small layered layout for dependency graphs, drawn as inline SVG (no script library).

Nodes are placed in layers, dependencies above the nodes that depend on them; a node with a
fixed `layer` keeps it, any other is put one layer below its lowest dependency (and no higher
than its `minlayer`).  An edge that skips layers gets a waypoint in every layer it crosses, so
that it runs between the boxes; the order inside each layer is chosen by a few sweeps of
barycentre ordering (the layers listed in `keep` keep the caller's order).  A layer wider than
the drawing wraps onto a second row.  Edges run from the top of a node to the bottom of the
node it depends on (an arrowhead at the dependency); an edge between two nodes of one row runs
side to side.

    nodes = [Node("a", [("title", "Model")]), Node("b", [("title", "Result")], deps=[("a", "uses")])]
    svg = render(nodes, width=1000, label="…")

The colours come from the stylesheet's tokens (section 9 of `style.css`), so the drawing
follows the light and dark themes.  `GRAPH_SCRIPT` highlights a node's dependencies on hover
and on keyboard focus.
"""
from __future__ import annotations

import html
from dataclasses import dataclass, field

from sitelib import INLINE_TOKENS, mark_math, mdi

LINE = {  # class -> (font size, line height, weight factor for the width estimate)
    "eyebrow": (10.5, 14, 0.62),
    "title": (14, 18, 0.56),
    "text": (12.5, 16, 0.53),
    "mono": (12, 16, 0.62),
    "stamp": (10, 14, 0.66),
}
PADX, PADY = 10, 9


def esc(s):
    return html.escape(str(s), quote=True)


def wrap(text, cls, width):
    size, _, k = LINE[cls]
    per = max(6, int((width - 2 * PADX) / (size * k)))
    words, rows, cur = text.split(" "), [], ""
    for w in words:
        if not cur:
            cur = w
        elif len(cur) + 1 + len(w) <= per:
            cur += " " + w
        else:
            rows.append(cur)
            cur = w
    if cur:
        rows.append(cur)
    out = []
    for r in rows:
        while len(r) > per:          # a long identifier: cut it
            out.append(r[:per - 1] + "…" if cls != "mono" else r[:per])
            r = r[per - 1:] if cls != "mono" else r[per:]
        out.append(r)
    return out


def math_lines(text, cls, width):
    """Wrap prose at spaces while keeping each formula together."""
    marked = mark_math(text)
    spans = [m for m in INLINE_TOKENS.finditer(marked) if not m[0].startswith("`")]
    if not spans:
        return [(cls, row, False) for row in wrap(text, cls, width)]
    size, _, k = LINE[cls]
    per = max(6, int((width - 2 * PADX) / (size * k)))
    words, start = [], 0
    for span in spans:
        words.extend((word, False) for word in marked[start:span.start()].split())
        words.append((span[0], True))
        start = span.end()
    words.extend((word, False) for word in marked[start:].split())
    rows, line, used, math = [], [], 0, False
    for word, formula in words:
        length = len(word) if not formula else len(word.strip("$").replace("\\", ""))
        if line and used + 1 + length > per:
            rows.append((cls, " ".join(line), math))
            line, used, math = [], 0, False
        used += bool(line) + length
        line.append(word)
        math = math or formula
    if line:
        rows.append((cls, " ".join(line), math))
    return rows


@dataclass
class Node:
    id: str
    content: list                      # [(class, text)]
    kind: str = "plain"                # css hook: k-<kind>
    href: str | None = None
    w: int = 220
    layer: int | None = None
    minlayer: int = 0
    deps: list = field(default_factory=list)   # [(id, edge kind)]
    status: str | None = None          # css hook: st-<status>
    stamp: str | None = None           # a status label printed in the node
    tip: str = ""                      # tooltip
    x: float = 0
    y: float = 0
    h: float = 0
    rows: list = field(default_factory=list)

    def measure(self):
        self.rows = []
        for cls, text in self.content:
            self.rows.extend(math_lines(text, cls, self.w) if cls in ("title", "text")
                             else [(cls, row, False) for row in wrap(text, cls, self.w)])
        hgt = PADY * 2 + sum(LINE[c][1] + (6 if math else 0) for c, _, math in self.rows)
        if self.stamp:
            hgt += LINE["stamp"][1] + 4
        self.h = hgt


def place(nodes, width=1000, gapx=18, gapy=54, top=14, keep=()):
    byid = {n.id: n for n in nodes}
    for n in nodes:
        for d, _ in n.deps:
            if d not in byid:
                raise KeyError(f"graph: node {n.id!r} depends on unknown node {d!r}")
    # layers
    done = {}

    def layer(n, seen=()):
        if n.id in done:
            return done[n.id]
        if n.id in seen:
            raise ValueError(f"graph: cycle through {n.id!r}")
        if n.layer is not None:
            done[n.id] = n.layer
            return n.layer
        deps = [byid[d] for d, _ in n.deps]
        val = max(n.minlayer, 0 if not deps else 1 + max(layer(d, seen + (n.id,)) for d in deps))
        done[n.id] = val
        return val

    for n in nodes:
        n.measure()
        layer(n)
    # an edge that skips layers gets a waypoint in each layer it crosses, so that it passes
    # between the boxes of that layer and not behind them
    chains = {}
    layers = {}
    for n in nodes:
        layers.setdefault(done[n.id], []).append(n)
    for n in nodes:
        for d, _ in n.deps:
            lc, lp = done[n.id], done[d]
            if lc - lp > 1:
                chain = []
                for lv in range(lc - 1, lp, -1):
                    w = Node(id=f"~{n.id}>{d}@{lv}", content=[], w=10)
                    w.dummy = True
                    done[w.id] = lv
                    layers[lv].append(w)
                    chain.append(w)
                chains[(n.id, d)] = chain
    # neighbours one layer up and one layer down
    up, down = {}, {}
    for n in nodes:
        for d, _ in n.deps:
            seq = [n.id] + [w.id for w in chains.get((n.id, d), [])] + [d]
            for a, b in zip(seq, seq[1:]):
                if done[a] - done[b] == 1:
                    up.setdefault(a, []).append(b)
                    down.setdefault(b, []).append(a)
    # crossing reduction: a few sweeps of barycentre ordering (stable, so that ties keep the
    # order the caller gave; the layers in `keep` keep it outright)
    order = sorted(layers)

    def frac(lst):
        return {x.id: (i + 0.5) / len(lst) for i, x in enumerate(lst)}

    sweeps = [(lv, lv - 1, up) for lv in order[1:]] + \
        [(lv, lv + 1, down) for lv in reversed(order[:-1])]
    for _ in range(4):
        for lv, ref, nb in sweeps:
            if lv in keep or ref not in layers:
                continue
            pos, own = frac(layers[ref]), frac(layers[lv])
            key = {x.id: (sum(pos[u] for u in nb[x.id]) / len(nb[x.id])
                          if nb.get(x.id) else own[x.id]) for x in layers[lv]}
            layers[lv].sort(key=lambda x: key[x.id])
    # coordinates; a layer wider than the drawing wraps onto a second row
    y = top
    for lv in order:
        row, rows = [], []
        tot = 0
        for n in layers[lv]:
            if row and tot + gapx + n.w > width - 8:
                rows.append(row)
                row, tot = [], 0
            tot += (gapx if row else 0) + n.w
            row.append(n)
        if row:
            rows.append(row)
        for r in rows:
            gaps = [gapx if not (getattr(a, "dummy", False) or getattr(b, "dummy", False)) else 8
                    for a, b in zip(r, r[1:])]
            tw = sum(n.w for n in r) + sum(gaps)
            x = (width - tw) / 2
            hmax = max([n.h for n in r if not getattr(n, "dummy", False)] or [20])
            for i, n in enumerate(r):
                if getattr(n, "dummy", False):
                    n.x, n.y, n.h = x, y, hmax
                else:
                    n.x, n.y = x, y + (hmax - n.h) / 2
                x += n.w + (gaps[i] if i < len(gaps) else 0)
            y += hmax + gapy * (0.55 if r is not rows[-1] else 1)
    return y - gapy + top, chains


def _side(child, parent):
    """A side-to-side edge between two nodes of one row."""
    if child.x > parent.x:
        x1, x2, s = child.x, parent.x + parent.w, -1
    else:
        x1, x2, s = child.x + child.w, parent.x, 1
    y1, y2 = child.y + child.h / 2, parent.y + parent.h / 2
    mx = (x1 + x2) / 2
    d = f"M{x1:.1f},{y1:.1f} C{mx:.1f},{y1:.1f} {mx:.1f},{y2:.1f} {x2 - 7 * s:.1f},{y2:.1f}"
    a = f"M{x2:.1f},{y2:.1f} l{-8 * s:.1f},-4.5 l0,9 z"
    return d, a


def _edge(child, parent, chain=()):
    """The path from `child` up to the node it depends on, `parent`, through the waypoints of
    `chain` (lowest first), and the arrowhead at `parent`."""
    if not chain and (child.y < parent.y + parent.h and parent.y < child.y + child.h):
        return _side(child, parent)
    first = chain[0] if chain else parent
    last = chain[-1] if chain else child
    # attach where the other end lies, so that a fan of edges spreads along the side
    x1 = min(max(first.x + first.w / 2, child.x + 14), child.x + child.w - 14)
    x2 = min(max(last.x + last.w / 2, parent.x + 14), parent.x + parent.w - 14)
    if child.y < parent.y:            # a wrapped row: the dependency is below
        y1, y2 = child.y + child.h, parent.y
        dy = (y2 - y1) / 2
        d = f"M{x1:.1f},{y1:.1f} C{x1:.1f},{y1 + dy:.1f} {x2:.1f},{y2 - dy:.1f} {x2:.1f},{y2 - 7:.1f}"
        return d, f"M{x2:.1f},{y2:.1f} l-4.5,-8 l9,0 z"
    pts = [(x1, child.y)]
    for w in chain:
        cx = w.x + w.w / 2
        pts += [(cx, w.y + w.h), (cx, w.y)]
    pts.append((x2, parent.y + parent.h + 7))
    d = [f"M{pts[0][0]:.1f},{pts[0][1]:.1f}"]
    for i in range(1, len(pts)):
        (xa, ya), (xb, yb) = pts[i - 1], pts[i]
        if i % 2 == 0 and chain and i < len(pts) - 1:   # straight through a waypoint's row
            d.append(f"L{xb:.1f},{yb:.1f}")
        else:
            dy = (ya - yb) / 2
            d.append(f"C{xa:.1f},{ya - dy:.1f} {xb:.1f},{yb + dy:.1f} {xb:.1f},{yb:.1f}")
    yb = parent.y + parent.h
    return " ".join(d), f"M{x2:.1f},{yb:.1f} l-4.5,8 l9,0 z"


def render(nodes, width=1000, label="", minwidth=820, cls="", gapx=18, keep=()):
    """The graph as an inline SVG inside a scrolling figure.  `keep`: the layers whose order
    the caller fixes (no crossing reduction there)."""
    height, chains = place(nodes, width, gapx=gapx, keep=keep)
    byid = {n.id: n for n in nodes}
    edges = []
    for n in nodes:
        for d, kind in n.deps:
            p, a = _edge(n, byid[d], chains.get((n.id, d), []))
            edges.append(f'<g class="ge e-{esc(kind)}" data-from="{esc(n.id)}" data-to="{esc(d)}">'
                         f'<path class="ge-line" d="{p}"/><path class="ge-head" d="{a}"/></g>')
    parts = []
    for n in nodes:
        deps = " ".join(d for d, _ in n.deps)
        st = f" st-{n.status}" if n.status else ""
        inner = [f'<title>{esc(n.tip)}</title>' if n.tip else "",
                 f'<rect class="gn-box" width="{n.w}" height="{n.h:.1f}" rx="2"/>']
        if n.status:
            inner.append(f'<rect class="gn-bar" width="4" height="{n.h:.1f}"/>')
        ty = PADY
        for c, text, math in n.rows:
            _, lh, _ = LINE[c]
            x = PADX + (2 if n.status else 0)
            if math:
                inner.append(f'<foreignObject x="{x}" y="{ty:.1f}" width="{n.w - x - PADX}" height="{lh + 6}">'
                             f'<div xmlns="http://www.w3.org/1999/xhtml" class="rg-math gt-{c}">'
                             f'{mdi(text)}</div></foreignObject>')
                ty += lh + 6
            else:
                ty += lh
                inner.append(f'<text class="gt-{c}" x="{x}" y="{ty - 4:.1f}">{esc(text)}</text>')
        if n.stamp:
            ty += LINE["stamp"][1] + 4
            inner.append(f'<text class="gt-stamp" x="{PADX + (2 if n.status else 0)}" y="{ty - 5:.1f}">'
                         f'{esc(n.stamp)}</text>')
        body = "".join(inner)
        g = (f'<g class="gn k-{esc(n.kind)}{st}" data-id="{esc(n.id)}" data-deps="{esc(deps)}" '
             f'transform="translate({n.x:.1f},{n.y:.1f})">{body}</g>')
        if n.href:
            g = f'<a class="gn-a" href="{esc(n.href)}" aria-label="{esc(n.tip or n.id)}">{g}</a>'
        else:
            g = g.replace('<g class="gn ', '<g tabindex="0" role="img" aria-label="'
                          + esc(n.tip or n.id) + '" class="gn ', 1)
        parts.append(g)
    return (f'<p class="rg-hint">The drawing is wider than the screen: scroll it sideways.</p>'
            f'<div class="rg-scroll {cls}"><svg class="rg-svg" viewBox="0 0 {width} {height:.0f}" '
            f'style="min-width:{minwidth}px" role="group" aria-label="{esc(label)}">'
            f'<g class="ge-all">{"".join(edges)}</g>{"".join(parts)}</svg></div>')


#: Highlights the dependencies of the node under the pointer or with the keyboard focus.
GRAPH_SCRIPT = """<script>
(function(){
  document.querySelectorAll('.rg-scroll').forEach(function(sc){if(sc.scrollWidth>sc.clientWidth)sc.scrollLeft=(sc.scrollWidth-sc.clientWidth)/2;});
  document.querySelectorAll('.rg-svg').forEach(function(svg){
    var nodes={};svg.querySelectorAll('.gn').forEach(function(g){nodes[g.getAttribute('data-id')]=g;});
    function closure(id){var seen={},todo=[id];while(todo.length){var x=todo.pop();if(seen[x])continue;seen[x]=1;
      var g=nodes[x];if(!g)continue;(g.getAttribute('data-deps')||'').split(' ').forEach(function(d){if(d)todo.push(d);});}return seen;}
    function on(id){var s=closure(id);svg.classList.add('rg-focus');
      Object.keys(nodes).forEach(function(k){nodes[k].classList.toggle('hl',!!s[k]);nodes[k].classList.toggle('hl-self',k===id);});
      svg.querySelectorAll('.ge').forEach(function(e){e.classList.toggle('hl',!!(s[e.getAttribute('data-from')]&&s[e.getAttribute('data-to')]));});}
    function off(){svg.classList.remove('rg-focus');svg.querySelectorAll('.hl,.hl-self').forEach(function(e){e.classList.remove('hl','hl-self');});}
    Object.keys(nodes).forEach(function(k){var g=nodes[k],t=g.closest('a')||g;
      t.addEventListener('mouseenter',function(){on(k);});t.addEventListener('mouseleave',off);
      t.addEventListener('focus',function(){on(k);});t.addEventListener('blur',off);});
  });
})();
</script>"""
