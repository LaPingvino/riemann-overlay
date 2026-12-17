#!/usr/bin/env python3
"""Render consequences.json to CONSEQUENCES.md: what the claimed results imply, and what is checked.

  python3 tools/consequences.py          write CONSEQUENCES.md
  python3 tools/consequences.py --check  exit 1 if a Lean name is missing from the statement index,
                                         an edge names an unknown node, or CONSEQUENCES.md is stale

An edge with `lean` is a theorem on this pin, standard three axioms (audit/PrintAxioms.lean). An edge
with `source` is a published implication, graded as in TOOLKIT.md. Reachability is AND over `from`:
a node is reached once every node in some edge's `from` is reached. A node is "in Lean" for a claim
when some all-Lean path reaches it from that claim.
"""
import csv, json, os, re, sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
DATA = os.path.join(ROOT, 'consequences.json')
OUT = os.path.join(ROOT, 'CONSEQUENCES.md')
INDEX = os.path.join(ROOT, 'forensics', 'statement_index.tsv')


def lean_names():
    csv.field_size_limit(10 ** 9)
    names = set()
    with open(INDEX, encoding='utf-8') as f:
        for row in csv.DictReader(f, delimiter='\t'):
            if row['tree'] == 'ours':
                names.add(f"{row['module']}:{row['name']}")
    return names


def def_exists(ref):
    """The index lists theorems only; a claim's Prop is a `def`, so look for it in the module's source."""
    mod, name = ref.split(':')
    path = os.path.join(ROOT, *mod.split('.')) + '.lean'
    if not os.path.exists(path):
        return False
    last = name.split('.')[-1]
    return re.search(r'^\s*(noncomputable\s+)?def\s+' + re.escape(last) + r'\b', open(path, encoding='utf-8').read(), re.M) is not None


def problems(d, names):
    ids = {c['id'] for c in d['claims']} | set(d['nodes'])
    out = []
    for e in d['edges']:
        for n in e['from'] + [e['to']]:
            if n not in ids:
                out.append(f'unknown node {n!r}')
        if 'lean' in e and e['lean'] not in names:
            out.append(f"Lean name not in the statement index: {e['lean']}")
        if 'lean' not in e and 'source' not in e:
            out.append(f"edge to {e['to']} has neither lean nor source")
    for c in d['claims']:
        if c['prop'] and not def_exists(c['prop']):
            out.append(f"claim Prop not defined in its module: {c['prop']}")
    return out


def reach(d, start):
    """Fixpoint. Returns {node: in_lean} for nodes reached from `start` plus unconditional edges."""
    got = {s: True for s in start}
    changed = True
    while changed:
        changed = False
        for e in d['edges']:
            if all(f in got for f in e['from']):
                lean = 'lean' in e and all(got[f] for f in e['from'])
                if e['to'] not in got or (lean and not got[e['to']]):
                    got[e['to']] = lean
                    changed = True
    return got


def edges_into(d, node, got):
    return [e for e in d['edges'] if e['to'] == node and all(f in got for f in e['from'])]


def route(e):
    if 'lean' in e:
        mod, name = e['lean'].split(':')
        return f'`{name}` ({mod.replace("Riemann.", "")})'
    return f"{e['source']} [{e['grade']}]"


def cell(t):
    return str(t).replace('|', '\\|')


def render(d):
    L = ['# CONSEQUENCES — what the claimed results of 2026 imply, and what is checked here', '',
         '*Generated from `consequences.json` by `tools/consequences.py`; edit the JSON, not this file.*', '',
         '**How to read.** A row marked **Lean** is a theorem on this pin with the standard three axioms: the',
         'consequence holds *if the claim holds*, checked by the kernel. A row marked **paper** is a published',
         'implication not formalised here, graded as in `TOOLKIT.md`. Nothing here asserts that a claim is',
         'true: each claim is unrefereed, and its status column says what has been built.', '',
         '## The claims', '', '| claim | as a Prop here | source | status |', '|---|---|---|---|']
    for c in d['claims']:
        prop = f"`{c['prop'].split(':')[1]}`" if c['prop'] else '—'
        L.append(f"| {cell(c['statement'])} | {prop} | {cell(c['source'])} | {cell(c['status'])} |")
    uncond = reach(d, [])
    for c in d['claims']:
        got = reach(d, [c['id']])
        rows = [n for n in got if n != c['id'] and n not in uncond]
        if not rows:
            continue
        L += ['', f"## If {c['id']} holds", '', '| consequence | route | status | could a formalisation fail? |',
              '|---|---|---|---|']
        for n in sorted(rows, key=lambda n: (not got[n], n)):
            for e in edges_into(d, n, got):
                status = '**Lean**' if got[n] and 'lean' in e else 'paper'
                L.append(f"| {cell(d['nodes'][n])} | {cell(route(e))} | {status} | {cell(e.get('couldFall', '—'))} |")
    L += ['', '## Proved here unconditionally along the way', '', '| result | theorem |', '|---|---|']
    for n in uncond:
        for e in edges_into(d, n, uncond):
            if 'lean' in e:
                L.append(f"| {cell(d['nodes'][n])} | {cell(route(e))} |")
    L += ['', '## Proven in the literature, not formalised here', '',
          '| result | source | could a formalisation fail? |', '|---|---|---|']
    for n in uncond:
        for e in edges_into(d, n, uncond):
            if 'lean' not in e:
                L.append(f"| {cell(d['nodes'][n])} | {cell(route(e))} | {cell(e.get('couldFall', '—'))} |")
    cheap = []
    for e in d['edges']:
        if 'lean' in e or not e['from']:
            continue
        starts = [c['id'] for c in d['claims'] if all(reach(d, [c['id']]).get(f) for f in e['from'])]
        if starts and str(e.get('couldFall', '')).startswith('low'):
            cheap.append((d['nodes'][e['to']], e, starts))
    L += ['', '## Cheapest next to formalise', '',
          'Paper edges whose premises are already in Lean from some claim, and graded "low" for failure risk.', '',
          '| consequence | from | source | note |', '|---|---|---|---|']
    for name, e, starts in sorted(cheap):
        L.append(f"| {cell(name)} | {', '.join(starts)} | {cell(e['source'])} [{e['grade']}] | {cell(e['couldFall'])} |")
    return '\n'.join(L) + '\n'


def main():
    d = json.load(open(DATA, encoding='utf-8'))
    bad = problems(d, lean_names())
    text = render(d)
    if '--check' in sys.argv:
        stale = not os.path.exists(OUT) or open(OUT, encoding='utf-8').read() != text
        for b in bad:
            print('  [FAIL]', b)
        if stale:
            print('  [FAIL] CONSEQUENCES.md is stale; run tools/consequences.py')
        print(f"  {len(d['edges'])} edges, {len(d['claims'])} claims; {'red' if bad or stale else 'green'}")
        sys.exit(1 if bad or stale else 0)
    for b in bad:
        print('  [WARN]', b)
    open(OUT, 'w', encoding='utf-8').write(text)
    print(f'wrote {OUT}')


if __name__ == '__main__':
    main()
