"""Shared helpers of the site builders: paths, escaping, the survey's Markdown, Lean highlighting
and links to the survey.

These lived in `build_assumptions.py` until 24 Nov 2026; the builders import them from here, so
that no builder imports another one (`build_assumptions` re-exports them).

    from sitelib import LEAN, SURVEY, esc, mdi, highlight, problem_link
"""
import html
import os
import re

HERE = os.path.dirname(os.path.abspath(__file__))
LEAN = os.path.dirname(HERE)
ATLAS = os.path.join(os.path.dirname(LEAN), "MobilityMatters", "data")
SURVEY = "https://debasishpattanayak.com/mobility-matters/"
HUB = "https://example.invalid"

from lean_syntax import CSS as SYNTAX_CSS, syntax_box  # noqa: E402,F401

# ---------------------------------------------------------------- internal reports

#: Reports that are process notes rather than research (plans, designs, audits, queues, prototypes,
#: progress logs, dated working notes, the assumption-split engineering notes, the hub audit): the
#: slug part of the rule.  `build_reports` files them under "Working notes"; `publish.py` leaves
#: their pages (and their referee reports) out of the public copy.
INTERNAL_SLUG_PATTERN = (
    r"(?:.*-(?:plan|design|audit|progress|prototype|migration|plan-result)"
    r"|.*-20\d\d-\d\d-\d\d[a-z]?|next-targets-.*|assumption-split-.*|hub-.*|fix-queue-.*"
    r"|defect-queue-.*|team-from-instance-plan|exploration-dfs-progress)")
#: A report slug (`proof/<slug>.md`) that is a working note.
INTERNAL_SLUG_RE = re.compile(r"^" + INTERNAL_SLUG_PATTERN + r"$")
#: A page `report-<slug>[-review].html` of a working note.
INTERNAL_REPORT_RE = re.compile(r"^report-" + INTERNAL_SLUG_PATTERN + r"(?:-review)?\.html$")

# ---------------------------------------------------------------- text helpers

INLINE_TOKENS = re.compile(
    r"`[^`\n]+`|(?<!\\)\$\$(?:\\.|[^$]|\$(?!\$))+?\$\$"
    r"|(?<![\\$])\$(?!\$)(?:\\.|[^$\n])+?\$"
    r"|\\\[[\s\S]+?\\\]|\\\([^\n]+?\\\)"
)
_BOUND_START = re.compile(r"(?<![\w\\])(?P<name>O|Theta|Omega|omega|Θ|Ω|ω|sqrt)\(")
_BOUND_NAMES = {"Theta": r"\Theta", "Θ": r"\Theta", "Omega": r"\Omega", "Ω": r"\Omega",
                "omega": r"\omega", "ω": r"\omega", "O": "O"}


def _bound_spans(text):
    """Find the balanced arguments of plain-text bounds in older report prose."""
    start = 0
    while match := _BOUND_START.search(text, start):
        start = match.end()
        depth = 1
        for end in range(start, len(text)):
            char = text[end]
            if char == "\n":
                break
            depth += (char == "(") - (char == ")")
            if depth == 0:
                arg = text[start:end]
                if arg and not any(ch in arg for ch in "`$\""):
                    arg = re.sub(r"(?<![\w\\])(log|min|max|exp)\b", r"\\\1 ", arg)
                    arg = re.sub(r"(?<![\w\\])sqrt\s+([A-Za-z0-9]+)", r"\\sqrt{\1}", arg)
                    name = match["name"]
                    latex = r"\sqrt{" + arg + "}" if name == "sqrt" else _BOUND_NAMES[name] + "(" + arg + ")"
                    yield match.start(), end + 1, "$" + latex + "$"
                start = end + 1
                break

def mark_math(text):
    """Delimit common plain-text formulas without modifying authored TeX or code."""
    def plain(text):
        out, pos = [], 0
        for start, end, latex in _bound_spans(text):
            out.extend((text[pos:start], latex))
            pos = end
        return "".join(out) + text[pos:]

    parts, pos = [], 0
    for match in INLINE_TOKENS.finditer(text):
        parts.extend((plain(text[pos:match.start()]), match[0]))
        pos = match.end()
    return "".join(parts) + plain(text[pos:])


def md(text):
    """Survey Markdown to HTML, keeping math in a single text node for KaTeX."""
    if not text:
        return ""
    protected = []

    def keep(match):
        text = match[0]
        value = html.escape(text, quote=False)
        protected.append("<code>" + value[1:-1] + "</code>" if text.startswith("`") else value)
        return f"\x00{len(protected) - 1}\x00"

    s = INLINE_TOKENS.sub(keep, mark_math(text))
    s = html.escape(s, quote=False)
    s = re.sub(r"\*\*(.+?)\*\*", r"<b>\1</b>", s, flags=re.S)
    s = re.sub(r"(?<![\w*])\*(?!\s)(.+?)(?<!\s)\*(?![\w*])", r"<i>\1</i>", s)
    s = re.sub("\x00(\\d+)\x00", lambda m: protected[int(m.group(1))], s)
    return "".join(f"<p>{p.strip()}</p>" for p in s.split("\n\n") if p.strip())


def mdi(text):
    """Survey Markdown rendered inline (paragraph breaks become line breaks)."""
    h = md(text)
    if h.startswith("<p>") and h.endswith("</p>"):
        h = h[3:-4]
    return h.replace("</p><p>", "<br>")


def esc(s):
    return html.escape(str(s), quote=True)


KW = re.compile(r"\b(theorem|lemma|def|noncomputable|abbrev|structure|inductive|class|instance|where|"
                r"by|fun|if|then|else|have|exact|intro|rintro|refine|rw|rwa|simp|simp_all|split_ifs|"
                r"by_cases|induction|with|unfold|apply|abel|norm_num|ext|rcases|obtain|fin_cases|"
                r"classical|first|show|rfl|match|deriving|open|in|let)\b")


def highlight(code):
    out = []
    for part in re.split(r"(/-[\s\S]*?-/)", code):
        if part.startswith("/-"):
            out.append(f'<span class="cm">{html.escape(part, quote=False)}</span>')
            continue
        lines = []
        for line in part.split("\n"):
            i = line.find("--")
            body, cm = (line[:i], line[i:]) if i >= 0 else (line, "")
            body = KW.sub(r'<span class="kw">\1</span>', html.escape(body, quote=False))
            lines.append(body + (f'<span class="cm">{html.escape(cm, quote=False)}</span>' if cm else ""))
        out.append("\n".join(lines))
    return "".join(out)


def problem_link(pid, variant=None):
    return SURVEY + f"#/problem/{pid}" + (f"/{variant}" if variant else "")
