"""Build teaching explainers with Lean excerpts resolved from current source.

Use --check to verify references without publishing; default writes pages + index.
Each lean-ref fence contains exactly one `relative/path.lean :: declaration`.
"""
import argparse
import html
import json
import re
from pathlib import Path

import layout
import md
import results_lean as lean
from sitelib import mdi
import leanindex as build_lean  # the Lean index (was the build_lean builder)

HERE = Path(__file__).resolve().parent
FENCE = re.compile(r'^```lean-ref\s*\n([^\n]+)\n```\s*$',re.M)
#: The first identifier of a paper in the article: a DOI or an arXiv number.
PAPER_RE = re.compile(r'https?://doi\.org/(10\.[^\s)>\]]+)|\bdoi:\s*(10\.[^\s,;)\]]+)'
                      r'|https?://arxiv\.org/abs/([0-9.]+(?:v\d+)?)|\barXiv:\s*([0-9]{4}\.[0-9]{4,5}(?:v\d+)?)')


def caption(decl):
    """The caption of a Lean excerpt: the file and the declaration, linked to its line on GitHub,
    and the declaration on the dependency graph when its full name is in the library index."""
    path = build_lean.repo_path(decl.path)
    line, full = decl.start, None
    try:
        text = Path(build_lean.LEAN, path).read_text()
    except OSError:
        text = ''
    if text and not re.fullmatch(r'L\d+-L\d+', decl.name):
        # the excerpt starts at its docstring or its `include`: link the line of the keyword
        short = decl.name.split('#')[0].split('.')[-1]
        kw = re.compile(r'^\s*(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|local|scoped|partial|'
                        r'nonrec|unsafe)\s+)*(?:theorem|lemma|def|abbrev|structure|instance|inductive|class)\s+'
                        r'(?:[\w.]*\.)?' + re.escape(short) + r'(?=[\s:(\[{⦃]|$)')
        lines = text.split('\n')
        for i in range(decl.start - 1, min(len(lines), decl.end if decl.end > 0 else len(lines))):
            if kw.match(lines[i]):
                line = i + 1
                break
        offset = sum(len(l) + 1 for l in lines[:line - 1])
        full = build_lean.full_name(path, decl.name.split('#')[0], build_lean.namespace_at(text, offset))
    gh = build_lean.github_url(path, line)
    bits = [f'<a href="{html.escape(build_lean.github_url(path))}">{html.escape(path)}</a>',
            f'<a href="{html.escape(gh)}">{html.escape(decl.name)} · line {line}</a>']
    if full:
        bits.append(f'<a href="{html.escape(build_lean.graph_url(full, "../"))}">graph</a>')
    return ' · '.join(bits)


def paper_link(source):
    """A link to the paper the article is about: the first DOI or arXiv number it cites."""
    m = PAPER_RE.search(source)
    if not m:
        return ''
    doi = (m[1] or m[2] or '').rstrip('.')
    if doi:
        return f'<a href="https://doi.org/{html.escape(doi)}">doi:{html.escape(doi)}</a>'
    ax = (m[3] or m[4]).rstrip('.')
    return f'<a href="https://arxiv.org/abs/{html.escape(ax)}">arXiv:{html.escape(ax)}</a>'


def source_box(stem, source, refs):
    """The box "Source and status" at the top of an explainer: what the article explains, with
    links derived from data the site already has (the refutation list, the entries of the page of
    results found false, the Lean files of the article's excerpts and the reports they cite)."""
    import refutations
    rows = []
    art = next((a for a in refutations.ARTICLES if a[0] == stem), None)
    try:
        errors = json.loads((HERE / 'false_results.json').read_text()).get('paper_errors', [])
    except (OSError, ValueError):
        errors = []
    entry = next((e for e in errors if e.get('explainer') == f'explainers/{stem}.html'), None)
    if art:
        _, src, claim, kind = art
        rows.append(('Status', f'<span class="ex-kind">{html.escape(refutations.KIND_LABEL[kind])}</span>'))
        rows.append(('Claim', f'{html.escape(src)}: <s>{html.escape(claim)}</s>'))
    paper = paper_link(source)
    if paper:
        rows.append(('Paper', paper))
    if art or entry:
        anchor = '#papers' if entry else '#refutations'
        rows.append(('Listed on', f'<a href="../false-results.html{anchor}">Results found false</a>'))
    # the reports: the entry's report, the result page of the same name, the reports of the Lean files
    reports = []
    def add_report(slug):
        if slug and (HERE / f'report-{slug}.html').exists() and slug not in reports:
            reports.append(slug)
    m = re.fullmatch(r'proof/([\w.-]+)\.md', (entry or {}).get('report', ''))
    add_report(m[1] if m else '')
    lean_pages, other_files = [], []
    for path in dict.fromkeys(lean.parse_ref(r)[0] for r in refs):
        path = build_lean.repo_path(str(path))
        stem_l = Path(path).stem
        if (HERE / f'lean-{stem_l}.html').exists():
            lean_pages.append(f'<a href="../lean-{stem_l}.html"><code>{html.escape(Path(path).name)}</code></a>')
            for slug, _ in build_lean.Module(str(Path(build_lean.LEAN, path))).reports():
                add_report(slug)
        else:
            other_files.append(f'<a href="{html.escape(build_lean.github_url(path))}"><code>'
                               f'{html.escape(Path(path).name)}</code></a>')
    if (HERE / 'results' / f'{stem}.html').exists():
        rows.append(('Result', f'<a href="../results/{stem}.html">The result page</a>'))
    if reports:
        rows.append(('Report', ' · '.join(f'<a href="../report-{s}.html">{mdi(build_lean.report_title(s))}</a>'
                                          for s in reports)))
    if lean_pages:
        rows.append(('Lean page', ' · '.join(lean_pages)))
    if other_files:
        rows.append(('Lean source', ' · '.join(other_files)))
    if not rows:
        return ''
    title = 'Source and status' if art else 'What this explains'
    return ('<aside class="ex-source" aria-label="' + title + '"><div class="ex-source-title">' + title + '</div><dl>'
            + ''.join(f'<dt>{k}</dt><dd>{v}</dd>' for k, v in rows) + '</dl></aside>')


def animation(stem):
    """The animation of the counterexample, when `explainers_src/anim/<stem>.json` records one
    (format: the head of `site/refanim.js`).  The data file is copied next to the pages."""
    src = Path(__file__).parent / 'explainers_src' / 'anim' / f'{stem}.json'
    if not src.is_file():
        return ''
    data = json.loads(src.read_text())                   # a malformed file stops the build
    if not data.get('frames'):
        return ''
    dst = Path(__file__).parent / 'explainers' / 'anim'
    dst.mkdir(parents=True, exist_ok=True)
    (dst / src.name).write_text(json.dumps(data, ensure_ascii=False, separators=(',', ':')))
    return (f'<div class="refanim" id="animation" data-src="anim/{stem}.json"></div>'
            '<noscript><p>The animation of the counterexample needs JavaScript; the article below '
            'describes the same execution step by step.</p></noscript>'
            '<script src="../refanim.js" defer></script>')


def render(path):
    source = path.read_text()
    title = next((l[2:].strip() for l in source.splitlines() if l.startswith('# ')), path.stem)
    body, pos, refs = [], 0, []
    for match in FENCE.finditer(source):
        body.append(md.convert(source[pos:match.start()])[1])
        decl = lean.extract(match[1].strip())
        refs.append(match[1].strip())
        cap = caption(decl)
        proof = (f'<details><summary>Read the proof</summary><pre><code>{lean.highlight(decl.proof,decl.short)}</code></pre></details>' if decl.proof else '')
        body.append(f'<figure><figcaption>{cap}</figcaption><pre><code>{lean.highlight(decl.statement,decl.short)}</code></pre>{proof}</figure>')
        pos=match.end()
    body.append(md.convert(source[pos:])[1])
    if not refs:
        raise ValueError(f'{path.name}: explainer must cite extracted Lean declarations')
    text = ''.join(body)
    # the first paragraph is the page's lede, inside the standard page header
    lede = ''
    m = re.match(r'\s*<p>(.*?)</p>', text, re.S)
    if m:
        lede, text = f'<p class="lede">{m.group(1)}</p>', text[m.end():]
    kind = 'Refutation' if path.stem.startswith('refutation-') else 'Proof explainer'
    head = ('<nav class="crumbs"><a href="../index.html">Home</a><span>/</span>'
            '<a href="index.html">Proof explainers</a><span>/</span><span>'+html.escape(title)+'</span></nav>'
            '<header><div class="eyebrow">Mobility Matters · '+kind.lower()+'</div><h1>'+html.escape(title)+'</h1>'+lede+'</header>'
            + source_box(path.stem, source, refs))
    return title, layout.page(title, head+animation(path.stem)+'<div class="prose explainer">'+text+'</div>', root='../', head_extra=EXPLAINER_CSS,
                              active='explainers'), refs


#: Code figures and tables may use the full width of the page; the prose keeps its measure.
EXPLAINER_CSS = ('<style>.explainer figure,.explainer pre,.explainer table{max-width:none}'
                 '.explainer figure{margin:1.4rem 0;padding:12px 14px;border:1px solid var(--line);'
                 'background:var(--bg-elev);border-radius:var(--radius)}.explainer figure pre{margin:0;overflow-x:auto}'
                 '.explainer figcaption{margin:0 0 .5rem;font-family:var(--mono)}'
                 '.explainer pre{overflow-x:auto}.explainer table{display:block;overflow-x:auto}'
                 '.explainer section>header>h2{margin-top:1.6em}.explainer>section:first-child>header>h2{margin-top:0}'
                 '.explainer figcaption{overflow-wrap:anywhere}'
                 '.ex-source{margin:0 0 1.8rem;padding:12px 16px;border:1px solid var(--line);'
                 'background:var(--bg-elev);max-width:72ch;font-size:.92rem;border-radius:var(--radius)}'
                 '.ex-source-title{font:var(--label);color:var(--muted);margin:0 0 6px}'
                 '.ex-source dl{display:grid;grid-template-columns:max-content minmax(0,1fr);gap:4px 14px;margin:0}'
                 '.ex-source dt{color:var(--muted);font-weight:500}.ex-source dd{margin:0;overflow-wrap:anywhere}'
                 '.ex-source .ex-kind{font:var(--label);color:var(--open)}'
                 '.ex-source s{text-decoration-color:var(--open)}.ex-source a code{color:var(--accent)}'
                 '@media (max-width:520px){.ex-source dl{grid-template-columns:minmax(0,1fr);gap:0}.ex-source dd{margin-bottom:6px}}</style>')


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check',action='store_true')
    parser.add_argument('--slug')
    args=parser.parse_args()
    sources=sorted((HERE/'explainers_src').glob('*.md'))
    if not args.check:
        approved=set(json.loads((HERE/'explainers_published.json').read_text()))
        sources=[p for p in sources if p.stem in approved]
    if args.slug:sources=[p for p in sources if p.stem==args.slug]
    if not sources:raise SystemExit('No matching explainer source')
    out=HERE/'explainers'
    cards=[]
    for source in sources:
        title,page,refs=render(source)
        if not args.check:
            out.mkdir(exist_ok=True)
            (out/(source.stem+'.html')).write_text(page)
        cards.append(f'<li><a href="{source.stem}.html">{html.escape(title)}</a></li>')
        print(f'{source.stem}: {len(refs)} source references verified')
    if not args.check and not args.slug:
        import refutations
        ref = {a[0] for a in refutations.published()}
        others = [c for c, src in zip(cards, sources) if src.stem not in ref]
        (out/'index.html').write_text(layout.page('Proof explainers',
            '<nav class="crumbs"><a href="../index.html">Home</a><span>/</span><span>Proof explainers</span></nav>'
            '<header><div class="eyebrow">Mobility Matters · explainers</div><h1>Reading the proofs</h1>'
            '<p class="lede">Guided explanations of established results and of the published claims the '
            'formalisation found false: source statements, exact scope, and Lean declarations read directly '
            'from the library.</p></header>'
            + refutations.section('../', more=True)
            + '<section class="home-section"><header><h2>Explainers</h2></header><ul>'+''.join(others)+'</ul></section>',
            root='../', active='explainers'))

if __name__=='__main__':main()
