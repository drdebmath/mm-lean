#!/usr/bin/env python3
"""Site search: `search.html` and its index `search-index.json`.

The index is made by reading the generated pages, so this builder runs last:

* every page: its title and its first paragraph;
* every entry of the survey on the pages under `statements/`: the survey's text and the name of
  its Lean statement, linked to its row;
* every declaration shown on a page `lean-*.html`: its name, linked to its section.

`build(root)` writes both files into `root`; `publish.py` calls it again on the public copy, so
the public index lists the public pages only.  The search itself is in the page: every word of
the query must occur in an entry; a match in the title counts more.
"""
import html
import json
import os
import pathlib
import re
import sys

import layout

HERE = pathlib.Path(__file__).resolve().parent
SKIP_DIRS = {"deps_src", "results_src", "explainers_src", "__pycache__", "node_modules"}
SKIP_PAGES = {"search.html", "404.html", "template.html"}

TAG = re.compile(r"<[^>]+>")
WS = re.compile(r"\s+")


def text_of(fragment: str, limit: int = 0) -> str:
    t = re.sub(r"<(script|style)\b.*?</\1>", " ", fragment, flags=re.S | re.I)
    t = WS.sub(" ", html.unescape(TAG.sub(" ", t))).strip()
    if limit and len(t) > limit:
        t = t[:limit].rsplit(" ", 1)[0] + "…"
    return t


def kind_of(rel: str) -> str:
    name = rel.rsplit("/", 1)[-1]
    if rel.startswith("statements/"):
        return "Statements"
    if rel.startswith("results/"):
        return "Results"
    if rel.startswith("explainers/"):
        return "Explainer"
    if rel.startswith("assumptions/"):
        return "Assumption"
    if rel.startswith("examples/"):
        return "Example"
    if name.startswith("report-"):
        return "Referee report" if name.endswith("-review.html") else "Report"
    if name.startswith("lean-") and name != "lean-intro.html":
        return "Lean file"
    return "Page"


def entries(root: pathlib.Path):
    out = []
    for dp, dirs, files in os.walk(root):
        dirs[:] = sorted(d for d in dirs if d not in SKIP_DIRS and not d.startswith("."))
        for f in sorted(files):
            if not f.endswith(".html"):
                continue
            path = pathlib.Path(dp) / f
            rel = path.relative_to(root).as_posix()
            if rel in SKIP_PAGES:
                continue
            doc = path.read_text(encoding="utf-8", errors="replace")
            if 'http-equiv="refresh"' in doc[:2000]:
                continue
            m = re.search(r"<h1[^>]*>(.*?)</h1>", doc, re.S) or re.search(r"<title>(.*?)</title>", doc, re.S)
            title = text_of(m.group(1)) if m else rel
            main = doc[doc.find("<main"):] if "<main" in doc else doc
            p = re.search(r'<p class="lede"[^>]*>(.*?)</p>', main, re.S) or re.search(r"<p[^>]*>(.*?)</p>", main, re.S)
            kind = kind_of(rel)
            out.append([kind, title, rel, text_of(p.group(1), 170) if p else ""])
            if rel.startswith("statements/"):
                for a in re.finditer(r'<article class="pl-row"[^>]*\bid="([^"]+)"[^>]*>(.*?)</article>', doc, re.S):
                    t = re.search(r'<p class="pl-text">(.*?)</p>', a.group(2), re.S)
                    if t:
                        out.append(["Survey entry", text_of(t.group(1), 200), f"{rel}#{a.group(1)}",
                                    f"{title} · {html.unescape(a.group(1))}"])
            elif kind == "Lean file":
                for d in re.finditer(r'<section id="(decl-[^"]+)" class="decl"', doc):
                    out.append(["Lean declaration", html.unescape(d.group(1))[5:].replace("-", "."),
                                f"{rel}#{d.group(1)}", title])
    return out


BODY = """<nav class="crumbs"><a href="index.html">Home</a><span>/</span><span>Search</span></nav>
<header><div class="eyebrow">Mobility Matters · search</div><h1>Search</h1>
<p class="lede">Search the pages, the survey's entries and the Lean declarations of this site.
Every word you type must occur; a part of a word or of a Lean name is enough.</p></header>
<form class="srch" role="search" onsubmit="return false">
<input id="q" type="search" placeholder="for example: gathering ring, crash, two colours, GridTwoRobots"
 autocomplete="off" autofocus aria-label="Search the site">
</form>
<div class="srch-kinds" id="kinds" role="group" aria-label="Kind of result"></div>
<p class="muted" id="status" aria-live="polite">Loading the index…</p>
<ol class="srch-res" id="res"></ol>
<noscript><p>The search needs JavaScript. The <a href="reports.html">reports</a>, the
<a href="results/index.html">results</a> and the <a href="lean.html">Lean files</a> each have a list.</p></noscript>
<style>
.srch input{width:100%;font:inherit;font-size:1.1rem;padding:.7rem .9rem;border:1px solid var(--line,#bbb);
 border-radius:var(--radius-sm);background:var(--bg-raised,transparent);color:inherit}
.srch-kinds{display:flex;flex-wrap:wrap;gap:.4rem;margin:.8rem 0}
.srch-kinds button{font:inherit;font-size:.85rem;padding:.25rem .7rem;border:1px solid var(--line,#bbb);
 border-radius:999px;background:none;color:inherit;cursor:pointer}
.srch-kinds button[aria-pressed=true]{background:var(--fg);color:var(--bg)}
.srch-res{list-style:none;padding:0;margin:1rem 0}
.srch-res li{padding:.7rem 0;border-top:1px solid var(--line)}
.srch-res a{font-weight:600;overflow-wrap:anywhere}
.srch-res .k{font:500 .72rem/1.4 var(--mono,monospace);color:var(--accent,inherit);display:block}
.srch-res p{margin:.2rem 0 0;overflow-wrap:anywhere}
.srch-res mark{background:var(--near-soft,#fe9);color:inherit;padding:0 .1em}
</style>
<script>
(function(){
var q=document.getElementById('q'),res=document.getElementById('res'),status=document.getElementById('status'),
    kinds=document.getElementById('kinds'),idx=null,low=null,kind='';
function esc(s){return s.replace(/[&<>"]/g,function(c){return {'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;'}[c]})}
function mark(s,words){var out=esc(s);words.forEach(function(w){if(w.length<2)return;
  out=out.replace(new RegExp('('+esc(w).replace(/[.*+?^${}()|[\\]\\\\]/g,'\\\\$&')+')(?![^<]*>)','ig'),'<mark>$1</mark>')});return out}
function run(){
  if(!idx)return;
  var words=q.value.toLowerCase().split(/\\s+/).filter(Boolean);
  history.replaceState(null,'',words.length?'?q='+encodeURIComponent(q.value):location.pathname);
  if(!words.length){res.innerHTML='';status.textContent=idx.length+' entries in the index.';return}
  var hits=[],count={};
  for(var i=0;i<idx.length;i++){
    var e=idx[i],t=low[i],score=0,ok=true;
    for(var j=0;j<words.length;j++){var w=words[j],a=t[0].indexOf(w);
      if(a>=0)score+=(a===0?12:8)+(t[0].length<60?2:0);
      else if(t[1].indexOf(w)>=0)score+=2; else{ok=false;break}}
    if(!ok)continue;
    if(e[0]==='Page'||e[0]==='Results'||e[0]==='Report')score+=3;
    count[e[0]]=(count[e[0]]||0)+1;
    if(!kind||e[0]===kind)hits.push([score,i]);
  }
  hits.sort(function(a,b){return b[0]-a[0]||a[1]-b[1]});
  var names=Object.keys(count).sort(function(a,b){return count[b]-count[a]}),total=0;
  names.forEach(function(k){total+=count[k]});
  kinds.innerHTML=(names.length>1?['']:[]).concat(names).map(function(k){
    return '<button type="button" data-k="'+esc(k)+'" aria-pressed="'+(k===kind)+'">'+(k?esc(k)+' '+count[k]:'All '+total)+'</button>'}).join('');
  var shown=hits.slice(0,80);
  res.innerHTML=shown.map(function(h){var e=idx[h[1]];
    return '<li><span class="k">'+esc(e[0])+'</span><a href="'+esc(e[2])+'">'+mark(e[1],words)+'</a>'+(e[3]?'<p class="muted">'+mark(e[3],words)+'</p>':'')+'</li>'}).join('');
  status.textContent=hits.length?(hits.length+' result'+(hits.length===1?'':'s')+(hits.length>80?', the first 80 shown':'')+'.'):'Nothing found. Try fewer or shorter words.';
}
kinds.addEventListener('click',function(ev){var b=ev.target.closest('button');if(!b)return;kind=b.dataset.k;run()});
var timer;q.addEventListener('input',function(){clearTimeout(timer);timer=setTimeout(function(){kind='';run()},90)});
var m=/[?&]q=([^&]*)/.exec(location.search);if(m)q.value=decodeURIComponent(m[1].replace(/\\+/g,' '));
fetch('search-index.json').then(function(r){if(!r.ok)throw 0;return r.json()}).then(function(d){
  idx=d;low=d.map(function(e){return [e[1].toLowerCase(),(e[3]+' '+e[2]).toLowerCase()]});run()
}).catch(function(){status.textContent='The search index could not be loaded.'});
})();
</script>
"""


def build(root) -> int:
    root = pathlib.Path(root)
    ents = entries(root)
    (root / "search-index.json").write_text(json.dumps(ents, ensure_ascii=False, separators=(",", ":")),
                                            encoding="utf-8")
    return len(ents)


def main() -> None:
    (HERE / "search.html").write_text(layout.page("Search", BODY, active=""), encoding="utf-8")
    n = build(HERE)
    size = (HERE / "search-index.json").stat().st_size
    print(f"search.html, search-index.json: {n} entries, {size / 1e6:.2f} MB")


if __name__ == "__main__":
    main()
