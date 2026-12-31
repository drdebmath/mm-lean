/* Animations of counterexamples ("where it fails") for the refutation articles.
 *
 * A page holds  <div class="refanim" data-src="anim/<slug>.json"></div>  and loads this script;
 * the script draws the execution recorded in the JSON file as an SVG that the reader can play,
 * pause and step through.  Nothing is simulated here: every frame is data.
 *
 * ---- the data format ------------------------------------------------------------------
 * {
 *   "title":   "short title of the animation",
 *   "claim":   "the claim that fails, in one sentence",
 *   "failLabel": "heading of the failure box (default: Here it fails.)",
 *   "basis":   "where the frames come from (the Lean theorem, the article's table, ...)",
 *   "space": {
 *     "nodes":  [{"id": "a", "x": 0, "y": 0, "label": "v0"}],      // optional (graphs, grids, rings)
 *     "edges":  [["a", "b"], ["b", "c", {"dash": true, "label": "1"}]], // optional third item: options
 *     "bounds": [xmin, ymin, xmax, ymax],                           // optional; else from the nodes
 *     "guides": [{"line": [x1, y1, x2, y2], "label": "L", "dash": true},
 *                {"circle": [cx, cy, r]}, {"text": [x, y, "words"]}]  // optional static drawings
 *   },
 *   "legend": [{"colour": "c1", "label": "colour A"}, {"mark": "visited", "label": "visited"}],
 *   "frames": [
 *     { "caption": "what happens in this step (one or two sentences)",
 *       "robots": [{"id": "r1", "at": "a", "colour": "c1", "label": "r1",
 *                   "state": "active"}],            // "at": a node id or [x, y]
 *       "nodes":  {"a": "visited", "b": "bad"},      // optional marks of nodes in this frame
 *       "edges":  {"a-b": "used"},                  // optional marks of edges ("a-b" as in "edges")
 *       "guides": [...],                            // optional drawings of this frame only
 *       "fail": "why the claim fails here"          // on the frame(s) where it fails
 *     } ]
 * }
 * Coordinates: x to the right, y DOWN (as in SVG), any unit; the drawing is scaled to fit.
 * Robot colours: "c1" … "c6" (the palette below), or "none" for a robot without lights.
 * Robot states: "active" (ring round it: it moves or is activated in this step), "idle" (default),
 * "crashed" (crossed out), "done" (terminated: square).  A robot with "active": true gets the ring whatever
 * its state (activated and terminated in the same step).  A legend entry with "square": true is drawn square.
 * Node marks: "visited", "unvisited", "bad" (red), "good" (green), "target" (ringed), "clean",
 * "contaminated", "guarded".  Edge marks: "used", "bad", "good", "clean", "contaminated".
 * Robots are matched by "id" from frame to frame and glide to their new place; several robots at
 * one place are drawn side by side (a tower), with their number.
 * A robot present in one frame and absent in the next disappears.
 */
(function () {
  'use strict';
  var NS = 'http://www.w3.org/2000/svg';
  var PAL = { c1: '#1d3fc4', c2: '#c2410c', c3: '#136b43', c4: '#7c3aed', c5: '#b45309', c6: '#0e7490', none: '#555' };
  var NODE = { visited: '#b9d9c6', unvisited: 'none', bad: '#f3b4ae', good: '#9fd5b5', clean: '#b9d9c6',
               contaminated: '#f3b4ae', guarded: '#c9d2f4', target: 'none' };
  var EDGE = { used: '#1d3fc4', bad: '#c0392b', good: '#136b43', clean: '#136b43', contaminated: '#c0392b' };
  var CSS = '.refanim{border:1px solid var(--line,#bbb);background:var(--bg-elev,#fff);border-radius:var(--radius,10px);margin:1.4rem 0;padding:14px 16px}' +
    '.refanim h3{margin:0 0 .2rem;font-size:1.05rem}.refanim .ra-claim{margin:0 0 .6rem;color:var(--muted,#555);font-size:.92rem}' +
    '.refanim svg{display:block;width:100%;height:auto;max-height:440px;background:var(--bg,#faf8f2);border:1px solid var(--line,#ddd)}' +
    '.refanim .ra-cap{min-height:4.2em;margin:.7rem 0 .3rem;font-size:.95rem}' +
    '.refanim .ra-fail{border-left:4px solid #c0392b;background:rgba(192,57,43,.09);padding:.5rem .7rem;margin:.4rem 0;font-size:.95rem}' +
    '.refanim .ra-fail b{color:#c0392b}.refanim .ra-ctl{display:flex;flex-wrap:wrap;align-items:center;gap:.5rem;margin-top:.5rem}' +
    '.refanim button{font:inherit;font-size:.85rem;padding:.3rem .7rem;border:1px solid var(--line-strong,#999);background:none;color:inherit;border-radius:6px;cursor:pointer}' +
    '.refanim button:hover{background:var(--bg-sunken,#eee)}.refanim input[type=range]{flex:1;min-width:120px}' +
    '.refanim .ra-step{font:500 .82rem var(--sans,sans-serif);color:var(--muted,#555)}' +
    '.refanim .ra-legend{display:flex;flex-wrap:wrap;gap:.3rem 1rem;font-size:.82rem;color:var(--muted,#555);margin-top:.5rem}' +
    '.refanim .ra-legend i{display:inline-block;width:.8em;height:.8em;border-radius:50%;margin-right:.35em;vertical-align:-.05em;border:1px solid #777}' +
    '.refanim .ra-basis{font-size:.8rem;color:var(--muted,#555);margin:.6rem 0 0}' +
    '.refanim text{font-family:var(--mono,monospace);fill:var(--fg,#222)}.refanim .ra-e{stroke:var(--muted,#888)}' +
    '.refanim .ra-n{stroke:var(--fg,#333)}';

  function el(name, attrs, parent) {
    var e = document.createElementNS(NS, name);
    for (var k in attrs) e.setAttribute(k, attrs[k]);
    if (parent) parent.appendChild(e);
    return e;
  }
  function esc(s) { return String(s).replace(/[&<>]/g, function (c) { return { '&': '&amp;', '<': '&lt;', '>': '&gt;' }[c]; }); }

  // plain-text formulas (C_i, C_(i-1), H_3, 2^k) in captions, as site/plainmath.py does for the pages
  function tx(s) {
    function it(t) { return t.replace(/-/g, '−').replace(/[A-Za-zα-ω]/g, '<var>$&</var>'); }
    return esc(s).replace(/(^|[^\w.\/])([A-Za-zα-ωΔ]|\d{1,3})(_|\^)(?:[({]([^(){}]{1,14})[)}]|(\d{1,3}|[A-Za-z])(?!\w))/g, function (m, pre, b, op, long, one) {
      if (op === '_' && /\d/.test(b)) return m;
      var t = op === '_' ? 'sub' : 'sup';
      return pre + '<span class="fm">' + (/\d/.test(b) ? b : '<var>' + b + '</var>') + '<' + t + '>' + it(long || one) + '</' + t + '></span>';
    });
  }

  function Player(host, data) {
    var sp = data.space || {}, nodes = {}, i;
    (sp.nodes || []).forEach(function (n) { nodes[n.id] = n; });
    function pos(at) { if (typeof at === 'string') { var n = nodes[at]; return n ? [n.x, n.y] : [0, 0]; } return at; }
    // bounds
    var b = sp.bounds;
    if (!b) {
      var xs = [], ys = [];
      (sp.nodes || []).forEach(function (n) { xs.push(n.x); ys.push(n.y); });
      data.frames.forEach(function (f) { (f.robots || []).forEach(function (r) { var p = pos(r.at); xs.push(p[0]); ys.push(p[1]); }); });
      b = [Math.min.apply(0, xs), Math.min.apply(0, ys), Math.max.apply(0, xs), Math.max.apply(0, ys)];
    }
    // the drawing is as wide as its box (so that the labels keep their size on a phone)
    var W = Math.max(330, Math.min(720, (host.clientWidth || 754) - 34)), narrow = W < 520;
    var w0 = Math.max(b[2] - b[0], 1e-9), h0 = Math.max(b[3] - b[1], 1e-9), pad = narrow ? 30 : 46;
    var sc = Math.min((W - 2 * pad) / w0, ((narrow ? 360 : 430) - 2 * pad) / h0);
    if (!isFinite(sc) || sc <= 0) sc = 1;
    var H = Math.max(120, Math.round(h0 * sc + 2 * pad));
    var ox = (W - w0 * sc) / 2, oy = (H - h0 * sc) / 2;
    function X(x) { return ox + (x - b[0]) * sc; }
    function Y(y) { return oy + (y - b[1]) * sc; }
    var nn = (sp.nodes || []).length, R = Math.max(8, Math.min(17, sc * 0.16 || 17));
    if (!nn) R = 10;

    host.innerHTML = '<h3>' + esc(data.title || 'Where it fails') + '</h3>' +
      (data.claim ? '<p class="ra-claim"><b>The claim:</b> ' + tx(data.claim) + '</p>' : '');
    var svg = el('svg', { viewBox: '0 0 ' + W + ' ' + H, role: 'img', 'aria-label': data.title || 'animation' }, host);
    var gGuide = el('g', {}, svg), gEdge = el('g', {}, svg), gNode = el('g', {}, svg), gFrame = el('g', {}, svg), gRob = el('g', {}, svg);

    function guide(g, parent) {
      if (g.line) { var l = g.line; el('line', { x1: X(l[0]), y1: Y(l[1]), x2: X(l[2]), y2: Y(l[3]), stroke: g.colour ? (PAL[g.colour] || g.colour) : '#999', 'stroke-width': 1.3, 'stroke-dasharray': g.dash ? '5 4' : '' }, parent);
        if (g.label) el('text', { x: X((l[0] + l[2]) / 2) + 6, y: Y((l[1] + l[3]) / 2) - 6, 'font-size': 12 }, parent).textContent = g.label; }
      if (g.circle) { var c = g.circle; el('circle', { cx: X(c[0]), cy: Y(c[1]), r: c[2] * sc, fill: 'none', stroke: g.colour ? (PAL[g.colour] || g.colour) : '#999', 'stroke-width': 1.3, 'stroke-dasharray': g.dash ? '5 4' : '' }, parent); }
      if (g.text) { var t = g.text; var te = el('text', { x: X(t[0]), y: Y(t[1]), 'font-size': narrow ? 11 : 12.5, 'text-anchor': 'middle' }, parent);
        te.textContent = t[2];
        // a text wider than the drawing is squeezed to fit, and kept inside the frame
        var est = t[2].length * (narrow ? 6.7 : 7.6), half = Math.min(est, W - 12) / 2;
        if (est > W - 12) { te.setAttribute('textLength', W - 12); te.setAttribute('lengthAdjust', 'spacingAndGlyphs'); }
        te.setAttribute('x', Math.max(6 + half, Math.min(W - 6 - half, X(t[0])))); }
    }
    (sp.guides || []).forEach(function (g) { guide(g, gGuide); });
    var edgeEl = {};
    (sp.edges || []).forEach(function (e) {
      var a = nodes[e[0]], c = nodes[e[1]], o = e[2] || {};
      if (!a || !c) return;
      var ln = el('line', { class: 'ra-e', x1: X(a.x), y1: Y(a.y), x2: X(c.x), y2: Y(c.y), 'stroke-width': 1.6, 'stroke-dasharray': o.dash ? '4 4' : '' }, gEdge);
      edgeEl[e[0] + '-' + e[1]] = ln; edgeEl[e[1] + '-' + e[0]] = ln;
      if (o.label) el('text', { x: (X(a.x) + X(c.x)) / 2 + 5, y: (Y(a.y) + Y(c.y)) / 2 - 5, 'font-size': 11 }, gEdge).textContent = o.label;
    });
    var nodeEl = {};
    (sp.nodes || []).forEach(function (n) {
      nodeEl[n.id] = el('circle', { class: 'ra-n', cx: X(n.x), cy: Y(n.y), r: R + 5, fill: 'none', 'stroke-width': 1.3 }, gNode);
      if (n.label) el('text', { x: X(n.x), y: Y(n.y) + R + 21, 'font-size': 11.5, 'text-anchor': 'middle' }, gNode).textContent = n.label;
    });

    var cap = document.createElement('p'); cap.className = 'ra-cap'; cap.setAttribute('aria-live', 'polite'); host.appendChild(cap);
    var fail = document.createElement('div'); fail.className = 'ra-fail'; fail.hidden = true; host.appendChild(fail);
    var ctl = document.createElement('div'); ctl.className = 'ra-ctl'; host.appendChild(ctl);
    ctl.innerHTML = '<button type="button" data-a="play">Play</button><button type="button" data-a="prev" aria-label="Previous step">◀ Step</button>' +
      '<button type="button" data-a="next" aria-label="Next step">Step ▶</button>' +
      '<input type="range" min="0" max="' + (data.frames.length - 1) + '" value="0" aria-label="Step"><span class="ra-step"></span>';
    var playBtn = ctl.querySelector('[data-a=play]'), range = ctl.querySelector('input'), stepLab = ctl.querySelector('.ra-step');
    if (data.legend && data.legend.length) {
      var lg = document.createElement('div'); lg.className = 'ra-legend';
      lg.innerHTML = data.legend.map(function (l) {
        var c = l.colour ? (PAL[l.colour] || l.colour) : (NODE[l.mark] || EDGE[l.mark] || 'none');
        return '<span><i style="background:' + c + ((l.mark || l.square) ? ';border-radius:2px' : '') + '"></i>' + tx(l.label) + '</span>';
      }).join('');
      host.appendChild(lg);
    }
    if (data.basis) { var bs = document.createElement('p'); bs.className = 'ra-basis'; bs.innerHTML = 'Source of the frames: ' + tx(data.basis); host.appendChild(bs); }

    // robot placement of a frame: id -> {x, y, r}
    function layout(f) {
      var groups = {}, out = {};
      (f.robots || []).forEach(function (r) {
        var p = pos(r.at), key = Math.round(X(p[0])) + ',' + Math.round(Y(p[1]));
        (groups[key] = groups[key] || []).push(r);
      });
      Object.keys(groups).forEach(function (k) {
        var g = groups[k], p = pos(g[0].at), n = g.length;
        g.forEach(function (r, j) {
          var dx = 0, dy = 0;
          if (n > 1) { var a = 2 * Math.PI * j / n - Math.PI / 2, d = R * (n === 2 ? 0.62 : 0.8); dx = d * Math.cos(a); dy = d * Math.sin(a); }
          out[r.id] = { x: X(p[0]) + dx, y: Y(p[1]) + dy, r: r, tower: n, dy: dy,
                        // a tower carries one label, the names of its robots, above it
                        label: n > 1 ? (j ? '' : g.map(function (q) { return q.label || ''; }).filter(Boolean).join(' + ')) : (r.label || '') };
        });
      });
      return out;
    }
    var lay = data.frames.map(layout), robEl = {}, cur = 0, timer = null, raf = null;
    var reduce = window.matchMedia && window.matchMedia('(prefers-reduced-motion: reduce)').matches;

    function drawRobots(a, c, t) {
      var seen = {};
      Object.keys(c).forEach(function (id) {
        var q = c[id], p = a[id] || q, x = p.x + (q.x - p.x) * t, y = p.y + (q.y - p.y) * t, r = q.r;
        var g = robEl[id];
        if (!g) {
          g = robEl[id] = el('g', {}, gRob);
          g._ring = el('circle', { r: R + 3.5, fill: 'none', stroke: '#111', 'stroke-width': 1.6, 'stroke-dasharray': '3 3' }, g);
          g._body = el('rect', { x: -R * 0.82, y: -R * 0.82, width: R * 1.64, height: R * 1.64, stroke: '#111', 'stroke-width': 1.2 }, g);
          g._x = el('path', { d: 'M' + (-R) + ' ' + (-R) + 'L' + R + ' ' + R + 'M' + (-R) + ' ' + R + 'L' + R + ' ' + (-R), stroke: '#111', 'stroke-width': 2.2 }, g);
          g._lab = el('text', { y: -R - 7, 'font-size': 11.5, 'text-anchor': 'middle' }, g);
        }
        seen[id] = 1; g.style.display = '';
        var small = q.tower > 2 ? 0.5 : q.tower > 1 ? 0.6 : 1;
        g.setAttribute('transform', 'translate(' + x.toFixed(1) + ',' + y.toFixed(1) + ') scale(' + small + ')');
        g._body.setAttribute('rx', r.state === 'done' ? 1 : R);
        g._body.setAttribute('fill', PAL[r.colour] || r.colour || PAL.none);
        g._ring.style.display = (r.state === 'active' || r.active) ? '' : 'none';
        g._x.style.display = r.state === 'crashed' ? '' : 'none';
        g._lab.textContent = q.label;
        g._lab.setAttribute('y', q.tower > 1 ? (-R - 9 - q.dy) / small : -R - 7);
        g._lab.setAttribute('font-size', 11.5 / small);
      });
      Object.keys(robEl).forEach(function (id) { if (!seen[id]) robEl[id].style.display = 'none'; });
    }
    function show(k, animate) {
      var prev = cur; cur = Math.max(0, Math.min(data.frames.length - 1, k));
      var f = data.frames[cur];
      range.value = cur; stepLab.textContent = 'step ' + (cur + 1) + ' of ' + data.frames.length;
      cap.innerHTML = tx(f.caption || '');
      fail.hidden = !f.fail; if (f.fail) fail.innerHTML = '<b>' + esc(data.failLabel || 'Here it fails.') + '</b> ' + tx(f.fail);
      Object.keys(nodeEl).forEach(function (id) {
        var m = (f.nodes || {})[id], n = nodeEl[id];
        n.setAttribute('fill', m && NODE[m] && NODE[m] !== 'none' ? NODE[m] : 'none');
        n.style.fill = m && NODE[m] && NODE[m] !== 'none' ? '' : 'var(--bg,#faf8f2)';
        n.setAttribute('stroke-width', m === 'target' ? 3 : 1.3);
        n.style.stroke = m === 'bad' || m === 'contaminated' ? '#c0392b' : '';
      });
      Object.keys(edgeEl).forEach(function (id) { edgeEl[id].style.stroke = ''; edgeEl[id].setAttribute('stroke-width', 1.6); });
      Object.keys(f.edges || {}).forEach(function (id) { var e = edgeEl[id]; if (e) { e.style.stroke = EDGE[f.edges[id]] || ''; e.setAttribute('stroke-width', 3.2); } });
      while (gFrame.firstChild) gFrame.removeChild(gFrame.firstChild);
      (f.guides || []).forEach(function (g) { guide(g, gFrame); });
      cancelAnimationFrame(raf);
      var a = lay[prev], c = lay[cur];
      if (!animate || reduce || prev === cur) { drawRobots(c, c, 1); return; }
      var t0 = null, dur = 650;
      (function tick(ts) {
        if (t0 === null) t0 = ts || performance.now();
        var t = Math.min(1, ((ts || performance.now()) - t0) / dur), e = t < 0.5 ? 2 * t * t : 1 - Math.pow(-2 * t + 2, 2) / 2;
        drawRobots(a, c, e);
        if (t < 1) raf = requestAnimationFrame(tick);
      })();
    }
    function stop() { clearInterval(timer); timer = null; playBtn.textContent = cur >= data.frames.length - 1 ? 'Replay' : 'Play'; }
    function play() {
      if (cur >= data.frames.length - 1) show(0, false);
      playBtn.textContent = 'Pause';
      timer = setInterval(function () {
        if (cur >= data.frames.length - 1) { stop(); return; }
        show(cur + 1, true);
        if (cur >= data.frames.length - 1) stop();
      }, 2600);
    }
    ctl.addEventListener('click', function (ev) {
      var a = ev.target.closest('button'); if (!a) return; a = a.dataset.a;
      if (a === 'play') { if (timer) stop(); else play(); }
      else { stop(); show(cur + (a === 'next' ? 1 : -1), true); stop(); }
    });
    range.addEventListener('input', function () { stop(); show(+range.value, false); stop(); });
    host.tabIndex = 0;
    host.addEventListener('keydown', function (ev) {
      if (ev.target.tagName === 'INPUT') return;
      if (ev.key === 'ArrowRight') { stop(); show(cur + 1, true); stop(); ev.preventDefault(); }
      if (ev.key === 'ArrowLeft') { stop(); show(cur - 1, true); stop(); ev.preventDefault(); }
    });
    show(0, false);
  }

  function start() {
    var hosts = document.querySelectorAll('.refanim[data-src]');
    if (!hosts.length) return;
    var st = document.createElement('style'); st.textContent = CSS; document.head.appendChild(st);
    Array.prototype.forEach.call(hosts, function (h) {
      fetch(h.getAttribute('data-src')).then(function (r) { if (!r.ok) throw 0; return r.json(); })
        .then(function (d) { if (d.frames && d.frames.length) new Player(h, d); })
        .catch(function () { h.textContent = 'The animation could not be loaded.'; });
    });
  }
  if (document.readyState === 'loading') document.addEventListener('DOMContentLoaded', start); else start();
})();
