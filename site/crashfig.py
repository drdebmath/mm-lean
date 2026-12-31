"""The drawing kit of the crash pages: robots, nodes and figures as inline SVG.

Moved out of `build_crash.py` on 24 Nov 2026 (`build_crash_lean.py` draws with it too).
"""
from sitelib import esc

ROBOT, CRASH, NODE, LINE, MUTED = "var(--accent)", "var(--near)", "var(--bg-elev)", "var(--line-strong)", "var(--muted)"


def svg(w, h, body, label):
    return (f"<svg viewBox=\"0 0 {w} {h}\" style=\"max-width:100%;height:auto\" role=\"img\" aria-label=\"{esc(label)}\">"
            f"{body}</svg>")


def robot(x, y, crashed=False):
    if crashed:
        return (f"<circle cx=\"{x}\" cy=\"{y}\" r=\"8\" fill=\"{CRASH}\"/>"
                f"<path d=\"M{x-4} {y-4}L{x+4} {y+4}M{x+4} {y-4}L{x-4} {y+4}\" stroke=\"var(--bg)\" stroke-width=\"2\"/>")
    return f"<circle cx=\"{x}\" cy=\"{y}\" r=\"8\" fill=\"{ROBOT}\"/>"


def text(x, y, s, size=12, anchor="middle", color=MUTED, weight="400"):
    return (f"<text x=\"{x}\" y=\"{y}\" font-size=\"{size}\" text-anchor=\"{anchor}\" fill=\"{color}\" "
            f"font-family=\"var(--sans)\" font-weight=\"{weight}\">{esc(s)}</text>")


def figure(inner, caption):
    return (f"<figure class=\"panel\" style=\"margin:18px 0\">{inner}"
            f"<figcaption class=\"muted\" style=\"margin-top:8px\">{caption}</figcaption></figure>")


def nodes_row(n, y, x0=30, gap=40, labels=None, shade=None):
    b = [f"<line x1=\"{x0 - 20}\" y1=\"{y}\" x2=\"{x0 + gap * (n - 1) + 20}\" y2=\"{y}\" stroke=\"{LINE}\" stroke-width=\"2\" stroke-dasharray=\"4 4\"/>"]
    for i in range(n):
        x = x0 + gap * i
        fill = "var(--near-soft)" if shade and shade(i) else NODE
        b.append(f"<circle cx=\"{x}\" cy=\"{y}\" r=\"8\" fill=\"{fill}\" stroke=\"{MUTED}\" stroke-width=\"1.5\"/>")
        if labels and labels[i] is not None:
            b.append(text(x, y + 26, str(labels[i]), 12))
    return b


def mini(x0, y, cells, title, note):
    """cells: list of counts on 3 nodes (left, me, right), me marked."""
    b = []
    for k, cnt in enumerate(cells):
        x = x0 + 34 * k
        b.append(f"<circle cx=\"{x}\" cy=\"{y}\" r=\"8\" fill=\"{NODE}\" stroke=\"{MUTED}\" stroke-width=\"1.5\"/>")
        for j in range(cnt):
            b.append(robot(x, y - 20 - 18 * j))
    b.append(f"<rect x=\"{x0 + 34 - 14}\" y=\"{y - 62}\" width=\"28\" height=\"76\" rx=\"6\" fill=\"none\" stroke=\"var(--accent)\" stroke-dasharray=\"3 3\"/>")
    b.append(text(x0 + 34, y + 32, title, 13, color="var(--fg)", weight="600"))
    b.append(text(x0 + 34, y + 50, note, 11))
    return b
