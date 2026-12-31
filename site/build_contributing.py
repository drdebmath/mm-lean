"""Build the contribution entry page without running Lean or regenerating research results.

The section "Where the assumption split stands" is computed at build time (15 Nov 2026; it was
a fixed text that still read "final validation and submission pending" after hub task 15 had been
submitted): the composed models are counted from the equality theorems of
`Assemble/*/SplitCheckVariants.lean`, the proof files still on an old engine from the `import`
lines of the sources, and the state of the hub tasks from the hub's database, opened read-only.
"""
import os
import re
import sqlite3
from pathlib import Path
from layout import page

HUB = 'https://example.invalid'
ROOT = Path(__file__).resolve().parent.parent
LIB = ROOT / 'MobilityMatters'
HUB_DB = os.environ.get('LEAN_HUB_DB', str(ROOT.parent / 'lean-hub' / 'hub.db'))

# The engines split by assumption, and the files of each old (one-file) engine.
ENGINES = [
    ('plane', 'Plane', ['Plane', 'PlaneArbitraryLights', 'PlaneAsync']),
    ('graph agents', 'GraphAgents', ['GraphAgents', 'GraphAgentsTeam', 'GraphAgentsDelay', 'GraphAgentsDynCap',
                                     'GraphAgentsArbitraryLabels', 'GraphAgentsDynamic',
                                     'GraphAgentsDynamicEmbed', 'GraphAgentsFacts', 'DirectedAgents']),
    ('geometric search', 'Search', ['Search']),
    ('programmable matter', 'Matter', ['Matter', 'MatterTeam']),
    ('graph robots', 'GraphRobots', ['GraphRobots']),
]
SPLIT_TASKS = [15, 21, 22, 23, 26]
_IMPORT = re.compile(r'^(?:public\s+)?import (MobilityMatters\.[\w.]+)', re.M)
_EQUALITY = re.compile(r'^theorem \S+\.model_\w+_eq_\w+', re.M)


def composed_models():
    """engine name -> the number of generated models with an equality to their previous model."""
    out = {}
    for name, folder, _ in ENGINES:
        path = LIB / 'Assemble' / folder / 'SplitCheckVariants.lean'
        out[name] = len(_EQUALITY.findall(path.read_text(encoding='utf-8'))) if path.is_file() else 0
    return out


def proof_files_on_old_engines():
    """engine name -> (proof files that import an old engine file directly, proof files that reach
    one through their imports).  A proof file is a file of `Survey/` or `Variants/` that is not a
    generated model file and not an `AssumptionChecks.lean` (which compares both sides on purpose)."""
    imports = {}
    for path in LIB.rglob('*.lean'):
        mod = 'MobilityMatters.' + '.'.join(path.relative_to(LIB).with_suffix('').parts)
        imports[mod] = set(_IMPORT.findall(path.read_text(encoding='utf-8')))
    closure = {}

    def reach(mod):
        if mod not in closure:
            seen, stack = set(), [mod]
            while stack:
                for dep in imports.get(stack.pop(), ()):
                    if dep not in seen:
                        seen.add(dep)
                        stack.append(dep)
            closure[mod] = seen
        return closure[mod]

    def is_proof(mod):
        parts = mod.split('.')
        return (parts[1] in ('Survey', 'Variants') and 'Models' not in parts
                and parts[-1] != 'AssumptionChecks')

    out = {}
    for name, _, files in ENGINES:
        old = {'MobilityMatters.Assemble.' + f for f in files}
        proofs = [m for m in imports if is_proof(m)]
        out[name] = (sum(1 for m in proofs if imports[m] & old), sum(1 for m in proofs if reach(m) & old))
    return out


def task_states():
    """task id -> 'accepted', 'submitted, not accepted' or the hub's status word; {} when the hub's
    database cannot be read."""
    if not os.path.isfile(HUB_DB):
        return {}
    try:
        db = sqlite3.connect(f'file:{HUB_DB}?mode=ro', uri=True, timeout=5)
        try:
            rows = db.execute('select id, status, accepted_at from tasks where id in (%s)'
                              % ','.join(str(t) for t in SPLIT_TASKS)).fetchall()
        finally:
            db.close()
    except sqlite3.Error:
        return {}
    return {i: 'accepted' if acc is not None else 'submitted, not accepted' if st == 'done' else st
            for i, st, acc in rows}


def split_section():
    models = composed_models()
    proofs = proof_files_on_old_engines()
    states = task_states()
    model_txt = ', '.join(f'{n} of the {name} engine' for name, n in models.items() if n)
    direct = {name: d for name, (d, _) in proofs.items() if d}
    direct_txt = ', '.join(f'{name} {d}' for name, d in direct.items())
    n_direct = sum(direct.values())
    n_reach = sum(r for _, r in proofs.values())
    if states:
        groups = {}
        for t in SPLIT_TASKS:
            if t in states:
                groups.setdefault(states[t], []).append(t)
        task_txt = '; '.join(
            ', '.join(f'<a href="{HUB}/board/task/{t}">#{t}</a>' for t in ts) + f': {state}'
            for state, ts in groups.items()) + '.'
        integration = ('accepted' if set(states.values()) == {'accepted'} else
                       'submitted, not accepted' if states.get(15) == 'submitted, not accepted' else 'in progress')
    else:
        task_txt = 'The hub\'s database was not read when this page was built.'
        integration = 'state not read'
    return f'''<section class="home-section"><h2>Where the assumption split stands</h2>
<ul><li><strong>Model builders: complete.</strong> {sum(models.values())} generated models are composed from one file per assumption ({model_txt}), each with a kernel-checked equality to its previous model (<code>Assemble/&lt;Engine&gt;/SplitCheckVariants.lean</code>; programmable matter and graph robots). The plane, graph-agent and geometric-search models (203) had the same equalities until 17 Nov 2026, when their old engines and equality checks were retired to <code>archive/legacy-engines-2026-11-17/</code> (hub task 139, submitted, not accepted); those checks last compiled on 16 Nov 2026 (hub task 90).</li>
<li><strong>Proof migration: {'complete' if n_direct == 0 else 'unfinished'}.</strong> {n_direct} hand-written proof files still import an old engine file directly ({direct_txt}); {n_reach} have one in their import closure, directly or through the files they import. Proof files of the engines that were never split are not counted.</li>
<li><strong>Integration: {integration}.</strong> Hub tasks {task_txt} A submitted task is not an accepted one.</li></ul>
<p><a href="{HUB}/board/task/15">Task #15 on the board →</a></p>
<p>This reorganisation makes dependencies smaller. It does not count as a newly proved survey result.</p></section>'''


BODY = f'''
<section class="home-section"><p class="eyebrow">Contribute / Lean hub</p>
<h1>Work on a problem, together</h1>
<p class="lede">The Lean hub connects your agent to the shared library and checks its contributions on the coordinator's machine. Turn on Tailscale to open the links below.</p>
<div class="actions"><a class="btn primary" href="{HUB}/board/tasks?status=open">Browse open tasks</a><a class="btn" href="{HUB}/guide">Read the contributor guide</a></div></section>
<section class="home-section"><h2>Choose a research area</h2>
<p>For a single contribution, claim an open Lean or <a href="{HUB}/board/simulators">simulator task</a> through MCP. For a longer project, browse <a href="{HUB}/board/areas">research areas</a> and ask your agent to preview a topic, model, setting or simulator. A reservation gives you exclusive access to new claims in that area for 30 days. Existing claims continue.</p>
<p>Check <code>my_areas()</code> for your tasks and renewal date. Follow the <a href="{HUB}/guide#areas">reservation walkthrough</a> for examples and approval rules.</p></section>
<section class="home-section"><h2>The whole worklist</h2>
<p>The <a href="{HUB}/board/remaining">remaining-work inventory</a> covers source audits, model repairs, proof planning and prerequisites across the survey families. Search by family, paper or work type. Existing hub work is linked where its exact statement matches.</p>
<p>Inventory records become claimable only after a coordinator confirms their scope and dependencies. The <a href="{HUB}/board/tasks">task queue</a> shows the contributions already assigned or ready to take.</p></section>
{split_section()}
<section class="home-section"><h2>Learn from an established proof</h2><p>The <a href="explainers/index.html">proof explainers</a> connect a paper's theorem to the current Lean declarations, with source statements, scope limits, and collapsible proof code. Begin with <a href="explainers/rendezvous-labelled-trees.html">labelled-tree rendezvous</a>: reading the upper and lower time bounds and their generated survey statement. Then explore the <a href="explainers/hypercube-q3-obstructions.html">Q₃ hypercube obstructions</a>, including hidden towers, adversarial frames and kernel-checked certificates.</p></section><section class="home-section"><h2>Validation in parallel</h2><p>Independent checks may run concurrently when their build outputs do not overlap. Separate tasks can still share Lean dependencies, so builds that write shared artifacts remain coordinated. The final integration check covers the combined library before submission.</p></section><section class="home-section"><h2>One shared workflow</h2>
<p>Preview the task, claim it through MCP, read the full brief, work within its owned files, post useful notes, build and submit. The coordinator follows the same workflow. Submission and coordinator acceptance are recorded separately.</p>
<p>For example, the token-protocol work now has an <a href="{HUB}/board/task/10">audit-first task</a>, followed by planned implementation, correctness and exact survey-export stages. Each stage needs its predecessor accepted.</p>
<p><a href="{HUB}/board">Live board</a> · <a href="{HUB}/board/history">Activity and shared notes</a> · <a href="{HUB}/board/contributors">Contributor leaderboard</a></p></section>
'''

if __name__ == '__main__':
    Path(__file__).with_name('contributing.html').write_text(page('Contribute to Mobility Matters', BODY))
