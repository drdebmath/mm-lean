(() => {
  const el = id => document.getElementById(id);
  const node = (tag, text) => {
    const n = document.createElement(tag);
    n.textContent = text;
    return n;
  };
  const order = proofs.map((_,i) => i).sort((a,b) =>
    proofs[b][4]-proofs[a][4] || proofs[b][3].length-proofs[a][3].length);
  const labels = proofs.map(([name,m]) => (name+' '+modules[m]).toLowerCase());
  function branch(i, path) {
    const [name,m,deps,users,files] = proofs[i];
    const box = node('details','');
    const title = node('summary',name);
    title.append(node('small',files+' external files · '+users.length+' users · '+deps.length+' dependencies'));
    box.append(title);
    box.addEventListener('toggle', () => {
      if (!box.open || box.children.length > 1) return;
      box.append(node('p', modules[m]));
      const link = node('a','Open module graph ↗');
      link.href = 'index.html#find='+encodeURIComponent(modules[m]);
      box.append(link);
      const permalink = node('a','Focus on this theorem');
      permalink.href = '?proof='+encodeURIComponent(name);
      box.append(' · ',permalink);
      if (files || !users.length) {
        const graph = node('a','Open result graph ↗');
        graph.href = 'index.html#find='+encodeURIComponent(name);
        box.append(' · ',graph);
      }
      for (const [label,list] of [['Depends on',deps],['Used by',users]]) {
        if (!list.length) continue;
        box.append(node('h3',label));
        for (const j of list)
          box.append(path.includes(j) || j===i ? node('p',proofs[j][0]+' (above)') : branch(j,[...path,i]));
      }
    });
    return box;
  }
  let rows,shown;
  function more() {
    for (const i of rows.slice(shown,shown+30)) el('matches').append(branch(i,[]));
    shown += 30;
    el('more').hidden = shown >= rows.length;
  }
  function filter() {
    const q = el('filter').value.trim().toLowerCase(), g = el('group').value;
    rows = order.filter(i => labels[i].includes(q) &&
      (g==='all' || g===(proofs[i][4]?'cross':proofs[i][3].length?'local':'none')));
    el('count').textContent = rows.length.toLocaleString()+' matches · ranked by distinct external files';
    el('matches').replaceChildren();
    shown=0;
    more();
  }
  el('filter').oninput = el('group').onchange = filter;
  el('more').onclick = more;
  const focus = new URLSearchParams(location.search).get('proof');
  if (focus) el('filter').value = focus;
  filter();
  if (focus) {
    const i = proofs.findIndex(r => r[0] === focus);
    if (i >= 0) {
      rows = [i];
      shown = 0;
      el('matches').replaceChildren();
      el('count').textContent = 'Focused theorem · clear the search to see all proofs';
      more();
      el('matches').firstChild.open = true;
    }
  }
})();
