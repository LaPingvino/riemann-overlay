#!/usr/bin/env python3
"""Cross-reference declarations across the Lean trees in ~/riemann-trees.

Input: the per-declaration indexes written by `tools/explorer -index`
(JSON lines: name, kind, file, line, stmt, tree, ext).  Each `ext` entry is a
name in Mathlib/Batteries/Lean core that the statement mentions, resolved at
the source level ([parsed]; see tools/explorer/main.go's package comment).
The trees are on different Mathlib pins, so a name is compared as a name.

Output (markdown on stdout, plus --json):
  1. anchors     — for each key Mathlib object, the declarations of each tree
                   whose statement mentions it;
  2. vocabulary  — the Mathlib names in each tree's statements, how many each
                   pair of trees shares, and the rarer names that recur in
                   three or more trees: the shared analytic core;
  3. candidates  — pairs of theorems in different trees whose statements use
                   the same set of distinctive Mathlib names and read alike
                   once binder names are erased: candidate restatements of one
                   result, the cross-references to check by hand or in Lean.

A candidate is a lead, never a claim: equal vocabulary and similar text do not
make two statements equivalent, and different pins can move a definition.

Usage:
  python3 -I tools/xref.py ~/riemann-trees/index [--json out.json] [--top 60]
"""
import argparse, collections, difflib, glob, json, math, os, re, sys

# tree label -> (index file stem, path prefix filter or None)
TREES = [
    ('riemann', 'riemann', 'src/Riemann'),
    ('zeta23', 'riemann', 'src/Zeta23'),
    ('sernau', 'grh', None),
    ('sernau-compact', 'grh-compact', None),
    ('oai', 'oai', None),
    ('alpoge', 'alpoge', None),
]

# proof families: a candidate inside one family is an edition concordance, not a cross-reference
FAMILY = {'riemann': 'ours', 'zeta23': 'ours', 'sernau': 'alpoge', 'sernau-compact': 'alpoge',
          'alpoge': 'alpoge', 'oai': 'oai'}

ANCHORS = [
    'RiemannHypothesis', 'riemannZeta', 'completedRiemannZeta', 'hurwitzZeta',
    'DirichletCharacter.LFunction', 'DirichletCharacter.IsPrimitive',
    'NumberField.dedekindZeta', 'LSeries', 'ArithmeticFunction.vonMangoldt',
    'Chebyshev.psi', 'Chebyshev.theta', 'analyticOrderAt', 'analyticOrderNatAt',
    'meromorphicOrderAt', 'logDeriv', 'mellin', 'Complex.Gamma', 'Gammaℝ',
    'Nat.Primes', 'ZMod', 'NumberField.RingOfIntegers', 'IsGalois',
    'ModularForm', 'jacobiTheta', 'jacobiTheta₂', 'EisensteinSeries',
]

SHORT = re.compile(r'^[^.]{1,3}$')
IDENT = re.compile(r"[A-Za-z_À-῿℀-⅏][\w'.À-῿₀-ₜ℀-⅏!?]*")
KEYWORDS = {'theorem', 'lemma', 'def', 'abbrev', 'instance', 'structure', 'class', 'fun', 'by',
            'forall', 'exists', 'Type', 'Prop', 'Sort', 'with', 'at', 'in', 'if', 'then', 'else',
            'match', 'let', 'have', 'show', 'from', 'private', 'protected', 'noncomputable'}


def load(index_dir):
    trees = {}
    for label, stem, prefix in TREES:
        p = os.path.join(index_dir, stem + '.jsonl')
        if not os.path.exists(p):
            print(f'(missing index {p}; tree {label} skipped)', file=sys.stderr)
            continue
        rows = []
        for line in open(p, encoding='utf-8'):
            d = json.loads(line)
            if prefix and not d['file'].startswith(prefix):
                continue
            if label == 'riemann' and d['file'].startswith('src/Zeta23'):
                continue
            d['ext'] = sorted({e for e in d.get('ext', []) if not SHORT.match(e)})
            rows.append(d)
        trees[label] = rows
    return trees


def shape(stmt, name):
    """Statement text with the declaration name and every non-global identifier erased."""
    s = stmt.split(':', 1)[1] if ':' in stmt else stmt
    s = re.sub(r'\s+', ' ', s)
    out = []
    for tok in re.findall(IDENT.pattern + r'|\S', s):
        if IDENT.fullmatch(tok) and tok not in KEYWORDS and '.' not in tok and not tok[0].isupper():
            out.append('_')
        else:
            out.append(tok)
    return out


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('index_dir'); ap.add_argument('--json'); ap.add_argument('--top', type=int, default=60)
    ap.add_argument('--min-names', type=int, default=3)
    a = ap.parse_args()
    trees = load(a.index_dir)
    labels = list(trees)
    out = {'trees': {}, 'anchors': {}, 'vocabulary': {}, 'candidates': []}

    print('# Cross-reference of the trees\n')
    print('| tree | declarations | theorems | with a Mathlib name in the statement |')
    print('|---|---:|---:|---:|')
    for t in labels:
        rows = trees[t]
        th = sum(r['kind'] in ('theorem', 'lemma') for r in rows)
        wx = sum(bool(r['ext']) for r in rows)
        out['trees'][t] = {'decls': len(rows), 'theorems': th, 'withExt': wx}
        print(f'| {t} | {len(rows):,} | {th:,} | {wx:,} |')

    # 1. anchors
    print('\n## 1. Anchors: statements that mention a key Mathlib object\n')
    print('| object | ' + ' | '.join(labels) + ' |')
    print('|---|' + '---:|' * len(labels))
    for an in ANCHORS:
        cells, ex = [], {}
        for t in labels:
            hits = [r for r in trees[t] if an in r['ext']]
            cells.append(str(len(hits)) if hits else '·')
            # shortest statements first: closest to the object itself
            ex[t] = [{'name': r['name'], 'kind': r['kind'], 'file': r['file'], 'line': r['line']}
                     for r in sorted(hits, key=lambda r: len(r.get('stmt', '')))[:8]]
        out['anchors'][an] = ex
        print(f'| `{an}` | ' + ' | '.join(cells) + ' |')

    # 2. vocabulary
    vocab = {t: collections.Counter(e for r in trees[t] for e in r['ext']) for t in labels}
    df = collections.Counter(e for t in labels for e in vocab[t])
    print('\n## 2. Vocabulary: Mathlib names in statements\n')
    print('Shared names between each pair of trees (diagonal: the tree\'s own count).\n')
    print('| | ' + ' | '.join(labels) + ' |')
    print('|---|' + '---:|' * len(labels))
    for t in labels:
        row = []
        for u in labels:
            row.append(f'{len(vocab[t]):,}' if t == u else f'{len(set(vocab[t]) & set(vocab[u])):,}')
        print(f'| {t} | ' + ' | '.join(row) + ' |')
    proof_trees = [t for t in ('sernau', 'sernau-compact', 'oai', 'alpoge') if t in vocab]
    core = [e for e in df if sum(e in vocab[t] for t in proof_trees) >= min(3, len(proof_trees))]
    total = {e: sum(vocab[t][e] for t in labels) for e in core}
    # rarer first: names every tree needs but few statements use
    core.sort(key=lambda e: total[e])
    nt = 'number-theoretic or analytic'
    focus = [e for e in core if re.search(r'Zeta|LFunction|LSeries|vonMangoldt|Chebyshev|Dirichlet|Prime|prime|'
                                          r'mellin|Gamma|logDeriv|Order|Residue|cpow|Fourier|NumberField|'
                                          r'Galois|Frob|theta|Theta|Modular|Hecke|Artin|Chebotarev|zeta', e)]
    out['vocabulary'] = {'core': core, 'focus': focus,
                         'perTree': {t: dict(vocab[t].most_common()) for t in labels}}
    print(f'\n**{len(core)}** Mathlib names occur in the statements of at least three of the proof trees '
          f'({", ".join(proof_trees)}). The {len(focus)} {nt} ones, with statement counts per tree:\n')
    print('| name | ' + ' | '.join(labels) + ' |')
    print('|---|' + '---:|' * len(labels))
    for e in focus[:a.top]:
        print(f'| `{e}` | ' + ' | '.join(str(vocab[t][e]) if vocab[t][e] else '·' for t in labels) + ' |')

    # 3. candidates
    N = sum(len(v) for v in trees.values())
    idf = {e: math.log(N / (1 + sum(vocab[t][e] for t in labels))) for e in df}
    buckets = collections.defaultdict(list)
    for t in labels:
        for r in trees[t]:
            if r['kind'] not in ('theorem', 'lemma') or not r.get('stmt'):
                continue
            key = tuple(e for e in r['ext'] if idf[e] > 4.0)
            if len(key) >= a.min_names:
                buckets[key].append((t, r))
    cands = []
    for key, items in buckets.items():
        ts = {t for t, _ in items}
        if len(ts) < 2 or len(items) > 400:
            continue
        by = collections.defaultdict(list)
        for t, r in items:
            by[t].append(r)
        tl = sorted(by)
        for i in range(len(tl)):
            for j in range(i + 1, len(tl)):
                for r1 in by[tl[i]][:60]:
                    s1 = shape(r1['stmt'], r1['name'])
                    for r2 in by[tl[j]][:60]:
                        s2 = shape(r2['stmt'], r2['name'])
                        sim = difflib.SequenceMatcher(None, s1, s2, autojunk=False).ratio()
                        if sim >= 0.6:
                            cands.append({'sim': round(sim, 3), 'weight': round(sum(idf[e] for e in key), 1),
                                          'names': list(key),
                                          'a': {'tree': tl[i], 'name': r1['name'], 'file': r1['file'], 'line': r1['line']},
                                          'b': {'tree': tl[j], 'name': r2['name'], 'file': r2['file'], 'line': r2['line']}})
    cands.sort(key=lambda c: (-c['sim'] * c['weight']))
    for c in cands:
        c['cross'] = FAMILY[c['a']['tree']] != FAMILY[c['b']['tree']]
    out['candidates'] = cands
    cross = [c for c in cands if c['cross']]
    within = collections.Counter((c['a']['tree'], c['b']['tree']) for c in cands if not c['cross'])
    print(f'\n## 3. Candidate restatements across trees\n')
    print(f'{len(cands)} pairs of theorems, in different trees, whose statements use the same set of at least '
          f'{a.min_names} distinctive Mathlib names (idf > 4) and read alike after binder names are erased '
          f'(similarity ≥ 0.6). Leads, not claims. Within one proof family (edition against edition): '
          + ', '.join(f'{x}–{y} {n}' for (x, y), n in within.most_common()) + '. '
          f'**Across families: {len(cross)}.** Top {a.top} of those:\n')
    print('| sim | names | tree A | tree B |')
    print('|---:|---|---|---|')
    for c in cross[:a.top]:
        nm = ', '.join(f'`{n}`' for n in c['names'][:4]) + (' …' if len(c['names']) > 4 else '')
        print(f"| {c['sim']} | {nm} | {c['a']['tree']}: `{c['a']['name']}` | {c['b']['tree']}: `{c['b']['name']}` |")
    # 4. name concordance between editions of one proof
    print('\n## 4. Name concordance between editions of one proof\n')
    print('A declaration of the first edition is matched in the second by full name, then by name with the '
          'leading `New.`/`Lib.` dropped, then by its last component when that is unique there.\n')
    print('| editions | first edition | matched: full | stripped | last component | unmatched |')
    print('|---|---:|---:|---:|---:|---:|')
    out['concordance'] = {}
    for x, y in (('sernau', 'sernau-compact'), ('sernau', 'alpoge'), ('sernau-compact', 'alpoge')):
        if x not in trees or y not in trees:
            continue
        strip = lambda n: re.sub(r'^(New|Lib)\.', '', n)
        full = {r['name'] for r in trees[y]}
        stripped = {strip(r['name']) for r in trees[y]}
        last = collections.Counter(r['name'].rsplit('.', 1)[-1] for r in trees[y])
        f = st = la = un = 0
        pairs = {}
        for r in trees[x]:
            n = r['name']
            if n in full: f += 1
            elif strip(n) in stripped: st += 1
            elif last[n.rsplit('.', 1)[-1]] == 1: la += 1
            else: un += 1
        out['concordance'][f'{x}/{y}'] = {'full': f, 'stripped': st, 'last': la, 'unmatched': un}
        print(f'| {x} → {y} | {len(trees[x]):,} | {f:,} | {st:,} | {la:,} | {un:,} |')
    if a.json:
        json.dump(out, open(a.json, 'w'), ensure_ascii=False, indent=1)


if __name__ == '__main__':
    main()
