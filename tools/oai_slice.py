#!/usr/bin/env python3
"""Cut a standalone, Mathlib-only Lean package out of github.com/openai/math.

The OpenAI library (`lean/`, 2.4 GB, 35 git dependencies) is one lake
package.  The ERH proof's import cone uses only `OAI.*`, `Mathlib.*` and
`Lean.*` modules, so it can be built on its own.  This script follows the
`import` lines from a root module, copies every in-tree module it reaches,
and writes a package around them:

  lean-toolchain      copied from the source tree
  lakefile.toml       one dependency: Mathlib at the source manifest's rev
  OAISlice.lean       imports the root module(s)
  ComparatorChallenges/<challenge>.lean   if given, copied unchanged
  SLICE.md            provenance: source commit, roots, counts, per-file SHA-256
  LICENSE             the source's Apache-2.0 licence

Usage:
  python3 -I tools/oai_slice.py SRC_LEAN_DIR OUT_DIR ROOT_MODULE [ROOT_MODULE...]
      [--challenge ComparatorChallenges/ExtendedRiemannHypothesis.lean]
      [--commit <openai/math commit>]

It reads only; it runs no code from the source tree.  It fails if the cone
imports anything other than OAI, Mathlib or Lean, since that would need a
dependency the package does not declare.
"""
import argparse, collections, hashlib, json, os, re, shutil, sys

IMPORT = re.compile(r'^\s*(?:public\s+|private\s+)?(?:meta\s+)?import\s+(?:all\s+)?(\S+)', re.M)
ALLOWED_EXTERNAL = {'Mathlib', 'Lean', 'Init', 'Std'}


def mod_path(root, mod):
    return os.path.join(root, *mod.split('.')) + '.lean'


def cone(src, roots):
    seen, external, todo = {}, collections.Counter(), list(roots)
    while todo:
        m = todo.pop()
        if m in seen:
            continue
        p = mod_path(src, m)
        if not os.path.exists(p):
            sys.exit(f'missing module {m} ({p})')
        text = open(p, encoding='utf-8').read()
        seen[m] = text
        for d in IMPORT.findall(text):
            if d.split('.')[0] == 'OAI':
                todo.append(d)
            else:
                external[d.split('.')[0]] += 1
    return seen, external


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('src'); ap.add_argument('out'); ap.add_argument('roots', nargs='+')
    ap.add_argument('--challenge'); ap.add_argument('--commit', default='unknown')
    a = ap.parse_args()

    mods, external = cone(a.src, a.roots)
    bad = set(external) - ALLOWED_EXTERNAL
    if bad:
        sys.exit(f'cone imports outside OAI/Mathlib/Lean: {sorted(bad)}')

    manifest = json.load(open(os.path.join(a.src, 'lake-manifest.json')))
    ml = next(p for p in manifest['packages'] if p['name'] == 'mathlib')

    if os.path.exists(a.out) and os.listdir(a.out):
        sys.exit(f'{a.out} exists and is not empty')
    os.makedirs(a.out, exist_ok=True)

    rows = []
    for m in sorted(mods):
        dst = mod_path(a.out, m)
        os.makedirs(os.path.dirname(dst), exist_ok=True)
        shutil.copyfile(mod_path(a.src, m), dst)
        data = open(dst, 'rb').read()
        rows.append((m, data.count(b'\n'), hashlib.sha256(data).hexdigest()))

    shutil.copyfile(os.path.join(a.src, 'lean-toolchain'), os.path.join(a.out, 'lean-toolchain'))
    for lic in ('LICENSE',):
        if os.path.exists(os.path.join(a.src, lic)):
            shutil.copyfile(os.path.join(a.src, lic), os.path.join(a.out, lic))
    if a.challenge:
        dst = os.path.join(a.out, a.challenge)
        os.makedirs(os.path.dirname(dst), exist_ok=True)
        shutil.copyfile(os.path.join(a.src, a.challenge), dst)

    with open(os.path.join(a.out, 'OAISlice.lean'), 'w') as f:
        f.write(''.join(f'import {r}\n' for r in a.roots))
    libs = '\n'.join(
        ['[[lean_lib]]', 'name = "OAISlice"', '',
         '[[lean_lib]]', 'name = "OAI"', 'globs = ["OAI.+"]'])
    if a.challenge:
        libs += '\n\n[[lean_lib]]\nname = "ComparatorChallenges"\nglobs = ["ComparatorChallenges.+"]'
    with open(os.path.join(a.out, 'lakefile.toml'), 'w') as f:
        f.write(f'''name = "oai-slice"
defaultTargets = ["OAISlice"]

[leanOptions]
autoImplicit = false

[[require]]
name = "mathlib"
git = "{ml['url']}"
rev = "{ml['rev']}"

{libs}
''')

    total = sum(r[1] for r in rows)
    by = collections.Counter(); nf = collections.Counter()
    for m, n, _ in rows:
        parts = m.split('.')
        k = '.'.join(parts[:4] if m.startswith('OAI.NumberTheory.ExtendedRiemannHypothesis.') else parts[:3])
        by[k] += n; nf[k] += 1
    with open(os.path.join(a.out, 'SLICE.md'), 'w') as f:
        f.write(f'# OAI slice\n\nCut by `tools/oai_slice.py` (riemann repo) from '
                f'github.com/openai/math at `{a.commit}`, directory `lean/`.\n'
                f'Apache-2.0, as the source; files are copied unchanged.\n\n'
                f'Roots: {", ".join("`"+r+"`" for r in a.roots)}\n\n'
                f'Toolchain `{open(os.path.join(a.src, "lean-toolchain")).read().strip()}`, '
                f'Mathlib `{ml["rev"]}`.\n\n'
                f'**{len(rows)} modules, {total} lines.** External imports: '
                f'{dict(external)}\n\n| lines | files | prefix |\n|---:|---:|---|\n')
        for k, n in by.most_common():
            f.write(f'| {n} | {nf[k]} | `{k}` |\n')
        f.write('\n## Files\n\n```\n')
        for m, n, h in rows:
            f.write(f'{h}  {n:6d}  {m}\n')
        f.write('```\n')
    print(f'{len(rows)} modules, {total} lines -> {a.out}')


if __name__ == '__main__':
    main()
