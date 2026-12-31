"""Shared HTML shell for the *Mobility Matters in Lean* website.

Every page on the site is produced by :func:`page`, which wraps a body of HTML
in a complete document: head (with the Google Fonts links and the shared
stylesheet), a sticky header carrying the site name, the main navigation and a
theme switch, the body itself inside ``<main class="container">``, and a footer
with the site map and the build date.

Usage::

    from layout import page

    html = page(
        "Report title",
        "<h1>Report title</h1><p>...</p>",
        root="../",          # prefix for links back to site/
        active="reports",    # nav key to mark as current
    )
"""

from __future__ import annotations

import datetime
import html as _html
import re

import plainmath

SITE_NAME = "Mobility Matters in Lean"

#: ``(key, label, href)`` — the key is what callers pass as ``active``.
#: Every entry appears in the navigation; the ones in :data:`NAV_MORE` sit in the
#: "More" menu on wide screens and under their group label on phones.
NAV_ITEMS = (
    ("home", "Home", "index.html"),
    ("results", "Results", "results/index.html"),
    ("open-problems", "Open Problems", "open-problems.html"),
    ("refutations", "Refutations", "false-results.html"),
    ("reports", "Reports", "reports.html"),
    ("lean", "Lean", "lean.html"),
    ("assumptions", "Assumptions", "assumptions/index.html"),
    ("progress", "Progress", "progress.html"),
    ("graph", "Dependency graph", "graph/index.html"),
    ("explainers", "Explainers", "explainers/index.html"),
    ("statements", "Statements side by side", "statements/index.html"),
    ("lean-intro", "Lean intro", "lean-intro.html"),
    ("verification", "Verification", "verification.html"),
    ("library", "Library", "library.html"),
    ("guide", "Contributor guide", "https://mac-studio.tail31773d.ts.net:8790/guide"),
)

#: The secondary pages, with the line that the "More" menu shows under each.
NAV_MORE = {
    "progress": "How much of the survey is formalised, family by family",
    "graph": "What each result rests on, and what rests on it",
    "explainers": "Guided readings of proofs and of the claims found false",
    "statements": "Each survey claim in its own words next to its Lean statement",
    "lean-intro": "How an assumption, a problem and a model become Lean code",
    "verification": "How the build, the kernel and the site are checked",
    "library": "The design of the Lean library and its migration",
    "guide": "Connect your agent and contribute through the Lean hub",
}

FONT_URL = (
    "https://fonts.googleapis.com/css2"
    "?family=Newsreader:ital,opsz,wght@0,6..72,400;0,6..72,500;0,6..72,600;1,6..72,400"
    "&family=IBM+Plex+Sans:wght@400;500;600"
    "&family=IBM+Plex+Mono:wght@400;600&display=swap"
)

PRECONNECT = (
    '<link rel="preconnect" href="https://fonts.googleapis.com">\n'
    '<link rel="preconnect" href="https://fonts.gstatic.com" crossorigin>'
)

_KATEX = "https://cdn.jsdelivr.net/npm/katex@0.19.1/dist"
KATEX_HEAD = f"""<link rel="stylesheet" href="{_KATEX}/katex.min.css"
  integrity="sha384-WwGtaC6ywCHxA5cstpj/3+xIZvTez8dq2IcBQaXRkenHZ7FVVq1ZROtURwfbtTlG" crossorigin="anonymous">
<script defer src="{_KATEX}/katex.min.js"
  integrity="sha384-a1WQdjRj162i159OYq041X6I4K8NenkrI09LlPmiHg0YOb7CR+wJOraXwK9abpnE" crossorigin="anonymous"></script>
<script defer src="{_KATEX}/contrib/auto-render.min.js"
  integrity="sha384-bjyGPfbij8/NDKJhSGZNP/khQVgtHUE5exjm4Ydllo42FwIgYsdLO2lXGmRBf5Mz" crossorigin="anonymous"></script>"""
KATEX_RENDER = r"""<script>
document.addEventListener("DOMContentLoaded", () => {
  const main = document.getElementById("main");
  if (!main || !window.renderMathInElement) return;
  const options = {
    delimiters: [
      {left: "$$", right: "$$", display: true},
      {left: "\\[", right: "\\]", display: true},
      {left: "\\(", right: "\\)", display: false},
      {left: "$", right: "$", display: false}
    ],
    ignoredTags: ["script", "noscript", "style", "textarea", "pre", "code", "option", "title", "text"],
    ignoredClasses: ["katex-ignore", "katex"],
    throwOnError: false,
    strict: "ignore"
  };
  renderMathInElement(main, options);
});
</script>"""
_MATH_EXCLUDED = re.compile(r"<(script|style|pre|code|textarea)\b[^>]*>.*?</\1>", re.I | re.S)
_MATH_DELIMITERS = re.compile(r"(?<!\\)\$\$[\s\S]+?\$\$|(?<!\\)\$[^$\n]+?(?<!\\)\$|\\\([\s\S]+?\\\)|\\\[[\s\S]+?\\\]")


def has_math(body: str) -> bool:
    text = re.sub(r"<[^>]*>", "", _MATH_EXCLUDED.sub(" ", body))
    return bool(_MATH_DELIMITERS.search(_html.unescape(text)))


#: Runs before the first paint: marks that scripts run, and applies the stored theme.
HEAD_SCRIPT = (
    "<script>(function(){var d=document.documentElement;d.classList.add('js');"
    "try{var t=localStorage.getItem('mm-theme');if(t==='light'||t==='dark')d.setAttribute('data-theme',t);}"
    "catch(e){}})();</script>"
)

#: The menu button, the "More" menu and the theme switch.
BODY_SCRIPT = """<script>
(function(){
  var h=document.querySelector('.site-header');if(!h)return;
  var t=h.querySelector('.nav-toggle');
  if(t)t.addEventListener('click',function(){var o=h.classList.toggle('nav-open');t.setAttribute('aria-expanded',o);});
  var m=h.querySelector('.nav-more'),b=m&&m.querySelector('button');
  function close(){if(m){m.classList.remove('open');b.setAttribute('aria-expanded','false');}}
  if(b){b.addEventListener('click',function(e){e.stopPropagation();var o=m.classList.toggle('open');b.setAttribute('aria-expanded',o);});
    document.addEventListener('click',function(e){if(!m.contains(e.target))close();});
    document.addEventListener('keydown',function(e){if(e.key==='Escape'){close();h.classList.remove('nav-open');if(t)t.setAttribute('aria-expanded','false');}});}
  var s=h.querySelector('.theme-toggle'),d=document.documentElement;
  function mode(){try{return localStorage.getItem('mm-theme')||'auto';}catch(e){return 'auto';}}
  function show(x){if(!s)return;s.setAttribute('data-mode',x);var l={auto:'Theme: follows the system',light:'Theme: light',dark:'Theme: dark'}[x];s.setAttribute('aria-label',l);s.title=l;}
  show(mode());
  if(s)s.addEventListener('click',function(){var n={auto:'light',light:'dark',dark:'auto'}[mode()];
    try{if(n==='auto')localStorage.removeItem('mm-theme');else localStorage.setItem('mm-theme',n);}catch(e){}
    if(n==='auto')d.removeAttribute('data-theme');else d.setAttribute('data-theme',n);show(n);});
})();
</script>"""

BRAND_MARK = (
    '<svg viewBox="0 0 28 28" aria-hidden="true">'
    '<circle class="brand-mark-ring" cx="14" cy="14" r="10" fill="none" stroke-width="2"/>'
    '<circle class="brand-mark-a" cx="14" cy="4" r="3.4"/>'
    '<circle class="brand-mark-b" cx="22.7" cy="19" r="3.4"/>'
    '<circle class="brand-mark-c" cx="5.3" cy="19" r="3.4"/></svg>'
)

CHEVRON = ('<svg viewBox="0 0 12 12" aria-hidden="true"><path d="M2.5 4.5 6 8l3.5-3.5" fill="none" '
           'stroke="currentColor" stroke-width="1.6" stroke-linecap="round" stroke-linejoin="round"/></svg>')

MENU_ICON = ('<svg viewBox="0 0 20 20" aria-hidden="true"><path d="M3 6h14M3 10h14M3 14h14" '
             'stroke="currentColor" stroke-width="1.7" stroke-linecap="round"/></svg>')

SEARCH_ICON = ('<svg viewBox="0 0 20 20" aria-hidden="true"><circle cx="8.6" cy="8.6" r="5.4" fill="none" '
               'stroke="currentColor" stroke-width="1.7"/><path d="m12.8 12.8 4.4 4.4" stroke="currentColor" '
               'stroke-width="1.7" stroke-linecap="round"/></svg>')

THEME_ICONS = (
    '<svg class="i-auto" viewBox="0 0 20 20" aria-hidden="true"><circle cx="10" cy="10" r="7" fill="none" '
    'stroke="currentColor" stroke-width="1.6"/><path d="M10 3a7 7 0 0 1 0 14z" fill="currentColor"/></svg>'
    '<svg class="i-sun" viewBox="0 0 20 20" aria-hidden="true"><circle cx="10" cy="10" r="3.6" fill="none" '
    'stroke="currentColor" stroke-width="1.6"/><path d="M10 1.8v2.2M10 16v2.2M1.8 10H4M16 10h2.2M4.2 4.2l1.6 1.6'
    'M14.2 14.2l1.6 1.6M4.2 15.8l1.6-1.6M14.2 5.8l1.6-1.6" stroke="currentColor" stroke-width="1.6" '
    'stroke-linecap="round"/></svg>'
    '<svg class="i-moon" viewBox="0 0 20 20" aria-hidden="true"><path d="M16.5 12.6A7 7 0 0 1 7.4 3.5a7 7 0 1 0 '
    '9.1 9.1z" fill="none" stroke="currentColor" stroke-width="1.6" stroke-linejoin="round"/></svg>'
)

#: The footer's site map: (heading, [(label, href)]).
FOOTER_GROUPS = (
    ("Results", (("Results", "results/index.html"), ("Open Problems", "open-problems.html"),
                 ("Reports", "reports.html"),
                 ("Where the work stands", "status.html#results"),
                 ("Progress", "progress.html"), ("Results found false", "false-results.html"))),
    ("Lean", (("Formalisations", "lean.html"), ("Lean intro", "lean-intro.html"),
              ("Verification", "verification.html"), ("Library", "library.html"),
              ("Dependency graph", "graph/index.html"),
              ("Statements side by side", "statements/index.html"))),
    ("Survey", (("Assumptions", "assumptions/index.html"), ("Worked examples", "examples/index.html"),
                ("All problems", "status.html#problems"))),
    ("About", (("How to cite", "cite.html"), ("Acknowledgements", "acknowledgements.html"),
               ("Licence", "cite.html#licence"), ("What changed", "changes.html"),
               ("Search", "search.html"))),
)


_CRUMBS = re.compile(r'<nav class="crumbs"[^>]*>.*?</nav>', re.S)
_SITE_EYEBROW = re.compile(r'\s*<(div|p) class="eyebrow">Mobility Matters · [^<]*</\1>')
_LOCAL_PATH = re.compile(r"/Users/[^/\s\"'<>]+/Research/")


def normalise(body: str) -> str:
    """The parts of a page that every builder must write alike.

    Plain-text formulas are typeset (:mod:`plainmath`); one breadcrumb separator (``›``); no line above the title that only repeats the breadcrumb;
    and paths relative to the project folder, never the path of the machine that built the page.
    """
    def crumbs(m):
        nav = re.sub(r"<span>\s*/\s*</span>|</a>\s*/\s*<a", lambda s: "<span>›</span>" if s.group(0).startswith("<span") else "</a><span>›</span><a", m.group(0))
        return nav.replace("<span>›</span>", '<span aria-hidden="true">›</span>')
    body = _CRUMBS.sub(crumbs, body, count=1)
    if _CRUMBS.search(body):
        body = _SITE_EYEBROW.sub("", body, count=1)
    return plainmath.typeset(_LOCAL_PATH.sub("", body))


def _link(root: str, key: str, label: str, href: str, active: str, extra: str = "") -> str:
    on = key == active
    cls = ' class="active"' if on else ""
    current = ' aria-current="page"' if on else ""
    target = href if href.startswith(("https://", "http://")) else root + href
    return f'<a href="{target}"{cls}{current}>{_html.escape(label)}{extra}</a>'


def _nav_html(root: str, active: str) -> str:
    primary, more = [], []
    for key, label, href in NAV_ITEMS:
        if key in NAV_MORE:
            more.append(_link(root, key, label, href, active,
                              f"<small>{_html.escape(NAV_MORE[key])}</small>"))
        else:
            primary.append(_link(root, key, label, href, active))
    has_active = " has-active" if active in NAV_MORE else ""
    out = primary
    if more:
        out.append(
            f'<div class="nav-more{has_active}">'
            f'<button type="button" aria-expanded="false" aria-haspopup="true">'
            f'More{CHEVRON}</button>'
            '<div class="nav-more-panel"><span class="nav-group-label">More</span>'
            + "".join(more) + "</div></div>")
    return "\n      ".join(out)


def _footer_html(root: str, built: str) -> str:
    cols = []
    for head, links in FOOTER_GROUPS:
        items = "".join(f'<li><a href="{root}{h}">{_html.escape(l)}</a></li>' for l, h in links)
        cols.append(f"<div><h2>{_html.escape(head)}</h2><ul>{items}</ul></div>")
    return f"""<footer class="site-footer">
  <div class="container footer-grid">
    <div class="footer-about">
      <p class="footer-brand">{SITE_NAME}</p>
      <p>A Lean 4 formalisation of the survey <em>Mobility Matters</em> on mobile robots and agents,
      and research reports on its open problems, each with a referee report.</p>
    </div>
    {''.join(cols)}
  </div>
  <div class="container footer-base">
    <span>Generated from the repository by <code>site/build_all.py</code></span>
    <span>Text <a href="https://creativecommons.org/licenses/by/4.0/">CC BY 4.0</a> · code MIT · <a href="{root}cite.html">How to cite</a></span>
    <span>Built {built}</span>
  </div>
</footer>"""


def page(
    title: str,
    body: str,
    *,
    root: str = "",
    head_extra: str = "",
    active: str = "",
) -> str:
    """Return a complete HTML document for one page.

    ``title``   page title (escaped); the site name is appended.
    ``body``    the page content, inserted verbatim as HTML.
    ``root``    relative prefix pointing back at ``site/`` (``""`` for pages in
                ``site/`` itself, ``"../"`` for pages one directory below).
    ``head_extra``  extra markup for ``<head>`` (stylesheets, meta tags).
    ``active``  key of the current navigation entry; it gets ``class="active"``.
    """
    title = (title or "").strip()
    if title and title != "Home":
        doc_title = f"{_html.escape(title)} · {SITE_NAME}"
    else:
        doc_title = SITE_NAME

    built = datetime.date.today().isoformat()

    body = normalise(body)
    use_katex = has_math(body)
    if use_katex:
        head_extra = KATEX_HEAD + "\n" + head_extra
    head_extra = head_extra.strip()
    head_extra_block = f"\n{head_extra}" if head_extra else ""

    return f"""<!DOCTYPE html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>{doc_title}</title>
{HEAD_SCRIPT}
{PRECONNECT}
<link rel="stylesheet" href="{FONT_URL}">
<link rel="stylesheet" href="{root}style.css">{head_extra_block}
</head>
<body>
<a class="skip-link" href="#main">Skip to content</a>
<header class="site-header">
  <div class="container bar">
    <a class="site-brand" href="{root}index.html" aria-label="{SITE_NAME}: home">{BRAND_MARK}<span>Mobility Matters <span class="brand-sub">in Lean</span></span></a>
    <nav class="site-nav" id="site-nav" aria-label="Main">
      {_nav_html(root, active)}
    </nav>
    <div class="header-tools">
      <a class="icon-btn search-link" href="{root}search.html" aria-label="Search" title="Search">{SEARCH_ICON}</a>
      <button type="button" class="icon-btn theme-toggle" data-mode="auto" aria-label="Theme">{THEME_ICONS}</button>
      <button type="button" class="icon-btn nav-toggle" aria-expanded="false" aria-controls="site-nav" aria-label="Menu">{MENU_ICON}</button>
    </div>
  </div>
</header>
<main class="container" id="main">
{body}
</main>
{_footer_html(root, built)}
{BODY_SCRIPT}
{KATEX_RENDER if use_katex else ""}
</body>
</html>
"""
