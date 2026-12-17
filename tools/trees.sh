#!/usr/bin/env bash
# Rebuild the side-by-side workspace (~/riemann-trees) from trees.json.
#
#   tools/trees.sh fetch    clone/download every tree, verify pins and hashes
#   tools/trees.sh slice    cut OpenAI's ERH cone to a Mathlib-only package (tools/oai_slice.py)
#   tools/trees.sh build    lake build the slice and print its axioms (needs elan; ~10 min, ~24 GB)
#   tools/trees.sh index    per-declaration index of every tree (tools/explorer -index)
#   tools/trees.sh xref     cross-reference the indexes (tools/xref.py) -> $W/xref.md, $W/xref.json
#   tools/trees.sh beal     check out OpenAI's Beal update, slice its cone, build it, print axioms (~10 min)
#   tools/trees.sh beal_check  re-check OpenAI's Beal: leanchecker --fresh (~21 min) and nanoda, an independent Rust kernel (~5 min)
#   tools/trees.sh all      fetch slice index xref (build is left out: it is the slow one)
#
# Every step is idempotent and reads only; nothing is written into this repository.
# Hashes come from COMPARISON.md §7 (Alpöge) and the commits in trees.json.
set -euo pipefail
REPO="$(cd "$(dirname "$0")/.." && pwd)"
W="${RIEMANN_TREES:-$HOME/riemann-trees}"
OAI_COMMIT=0a7d702ba75db81ba09de7600adeefcd637588c1
OAI_BEAL_COMMIT=d8a83e95f2784780115951f4e26343f0de305676   # update of 2026-12-14: Beal (SESSION 455)
SERNAU_COMMIT=72fead102f663d5c7a407964a13dc0cf9d977207
ALPOGE_SHA=9631b4f020199e580ba86178cb56c6e9b09f690c2369a80dc4334aa93f49c7fc
mkdir -p "$W"

fetch() {
  if [ ! -d "$W/sernau/repo" ]; then
    git clone -q https://github.com/lsernau/grh-lean.git "$W/sernau/repo"
  fi
  git -C "$W/sernau/repo" checkout -q "$SERNAU_COMMIT"
  echo "sernau: $(git -C "$W/sernau/repo" rev-parse HEAD)"

  if [ ! -d "$W/oai-full" ]; then
    git clone -q --filter=blob:none --no-checkout https://github.com/openai/math.git "$W/oai-full"
  fi
  git -C "$W/oai-full" checkout -q "$OAI_COMMIT"
  echo "oai: $(git -C "$W/oai-full" rev-parse HEAD)"

  if [ ! -d "$W/alpoge/lean" ]; then
    mkdir -p "$W/alpoge/parts"
    grep -E '^[0-9a-f]{64}  lean\.tar\.gz\.part' "$REPO/COMPARISON.md" > "$W/alpoge/parts/SHA256SUMS"
    ( cd "$W/alpoge/parts"
      for i in $(seq -w 1 14); do curl -sSfL -o "lean.tar.gz.part$i" "https://alpo.ge/lean.tar.gz.part$i" & done; wait
      sha256sum -c --quiet SHA256SUMS
      cat lean.tar.gz.part* > ../lean.tar.gz )
    echo "$ALPOGE_SHA  $W/alpoge/lean.tar.gz" | sha256sum -c --quiet
    tar xzf "$W/alpoge/lean.tar.gz" -C "$W/alpoge"
    rm -r "$W/alpoge/parts"
  fi
  echo "alpoge: $(sha256sum "$W/alpoge/lean.tar.gz" | cut -c1-16)… (expected ${ALPOGE_SHA:0:16}…)"
}

slice() {
  if [ ! -d "$W/oai" ]; then
    python3 -I "$REPO/tools/oai_slice.py" "$W/oai-full/lean" "$W/oai" \
      OAI.NumberTheory.ExtendedRiemannHypothesis.Main OAI.NumberTheory.ExtendedRiemannHypothesis.FormalConjectures \
      --challenge ComparatorChallenges/ExtendedRiemannHypothesis.lean --commit "$OAI_COMMIT"
  fi
  head -12 "$W/oai/SLICE.md" | grep modules
}

build() {
  ( cd "$W/oai" && lake exe cache get && lake build )
  cat > "$W/oai/AxiomCheck.lean" <<'EOF'
import OAI.NumberTheory.ExtendedRiemannHypothesis.Main
import OAI.NumberTheory.ExtendedRiemannHypothesis.FormalConjectures
#print axioms OAI.NumberTheory.ExtendedRiemannHypothesis.riemannHypothesis
#print axioms OAI.NumberTheory.ExtendedRiemannHypothesis.dedekindZeta_criticalLine
#print axioms OAI.NumberTheory.ExtendedRiemannHypothesis.exists_heckeLFunction
#print axioms OAI.NumberTheory.ExtendedRiemannHypothesis.exists_artinLFunction
#print axioms OAI.NumberTheory.GRH.generalized_riemann_hypothesis
#print axioms OAI.NumberTheory.ERH.extended_riemann_hypothesis
example : RiemannHypothesis := OAI.NumberTheory.ExtendedRiemannHypothesis.riemannHypothesis
EOF
  ( cd "$W/oai" && lake env lean AxiomCheck.lean )
}

# OpenAI's Beal claim (d8a83e95): sparse worktree of lean/, slice, build, axioms. Same Mathlib pin as the
# ERH slice, so its .lake/packages is hard-linked rather than fetched again.
beal() {
  if [ ! -d "$W/oai-d8a8" ]; then
    git -C "$W/oai-full" fetch -q origin
    git -C "$W/oai-full" worktree add -q --no-checkout "$W/oai-d8a8" "$OAI_BEAL_COMMIT"
    git -C "$W/oai-d8a8" sparse-checkout set --no-cone '/lean/OAI/' '/lean/ComparatorChallenges/' \
      '/lean/lean-toolchain' '/lean/lake-manifest.json' '/lean/LICENSE' '/LICENSE'
    git -C "$W/oai-d8a8" checkout -q "$OAI_BEAL_COMMIT"
  fi
  if [ ! -d "$W/oai-beal" ]; then
    python3 -I "$REPO/tools/oai_slice.py" "$W/oai-d8a8/lean" "$W/oai-beal" \
      OAI.NumberTheory.Beal.Main OAI.NumberTheory.Beal.GCD OAI.NumberTheory.Beal.FermatLastTheorem \
      --challenge ComparatorChallenges/Beal.lean --commit "$OAI_BEAL_COMMIT"
    mkdir -p "$W/oai-beal/.lake"
    [ -d "$W/oai/.lake/packages" ] && cp -al "$W/oai/.lake/packages" "$W/oai-beal/.lake/" && cp "$W/oai/lake-manifest.json" "$W/oai-beal/"
  fi
  ( cd "$W/oai-beal" && { [ -d .lake/packages/mathlib ] || lake exe cache get; } && lake build )
  cat > "$W/oai-beal/BealAxiomCheck.lean" <<'EOF2'
import OAI.NumberTheory.Beal.Main
import OAI.NumberTheory.Beal.GCD
import OAI.NumberTheory.Beal.FermatLastTheorem
#print axioms OAI.NumberTheory.Beal.conjecture
#print axioms BealConjecture.beal_conjecture
#print axioms OAI.NumberTheory.Beal.fermatLastTheorem
#print axioms OAI.NumberTheory.Beal.Spectral.inequality
example : BealConjecture.bealConjecture ↔ ∀ {A B C x y z : ℕ},
    A ≠ 0 → B ≠ 0 → C ≠ 0 → 2 < x → 2 < y → 2 < z →
    A^x + B^y = C^z → 1 < Finset.gcd {A, B, C} id := Iff.rfl
example : FermatLastTheorem := OAI.NumberTheory.Beal.fermatLastTheorem
EOF2
  diff <(sed -n '/^def bealConjecture/,/^$/p' "$W/oai-beal/ComparatorChallenges/Beal.lean") \
       <(sed -n '/^def bealConjecture/,/^$/p' "$W/oai-beal/OAI/NumberTheory/Beal/GCD.lean") && echo "comparator def: identical"
  ( cd "$W/oai-beal" && lake env lean BealAxiomCheck.lean )
}

# views with the library under src/, as tools/explorer expects; hard links, no copies
views() {
  rm -rf "$W/oai-src" "$W/riemann-src"
  mkdir -p "$W/oai-src/src" "$W/riemann-src/src"
  cp -al "$W/oai/OAI" "$W/oai/ComparatorChallenges" "$W/oai-src/src/"
  cp "$W/oai/lake-manifest.json" "$W/oai/lean-toolchain" "$W/oai-src/"
  cp -al "$REPO/Riemann" "$REPO/Riemann.lean" "$REPO/vendor/zeta23/Zeta23" "$REPO/vendor/zeta23/Zeta23.lean" "$W/riemann-src/src/"
  cp "$REPO/lake-manifest.json" "$REPO/lean-toolchain" "$W/riemann-src/"
}

index() {
  views
  mkdir -p "$W/index" "$W/extcache" "$W/explorer-data"
  go -C "$REPO/tools/explorer" build -o "$W/explorer-bin" .
  local X="$W/explorer-bin" C=(-statements -ext-cache "$W/extcache")
  "$X" -src "$W/riemann-src" -commit "$(git -C "$REPO" rev-parse HEAD)" -repo local -edition riemann -dot 1 "${C[@]}" \
       -out "$W/explorer-data/riemann" -index "$W/index/riemann.jsonl"
  "$X" -src "$W/oai-src" -commit "$OAI_COMMIT" -repo https://github.com/openai/math/lean -edition oai-erh -dot 1 "${C[@]}" \
       -out "$W/explorer-data/oai" -index "$W/index/oai.jsonl"
  for e in grh grh-compact; do
    "$X" -src "$W/sernau/repo/$e" -commit "$SERNAU_COMMIT" -repo "https://github.com/lsernau/grh-lean/$e" -edition "$e" -dot 1 "${C[@]}" \
         -out "$W/explorer-data/$e" -index "$W/index/$e.jsonl"
  done
  # Alpöge's release carries no licence: its index stays local, like the explorer's -statements default
  "$X" -src "$W/alpoge/lean" -commit "$ALPOGE_SHA" -repo https://alpo.ge -edition alpoge "${C[@]}" \
       -out "$W/explorer-data/alpoge" -index "$W/index/alpoge.jsonl"
}

xref() {
  python3 -I "$REPO/tools/xref.py" "$W/index" --json "$W/xref.json" --top 60 > "$W/xref.md"
  echo "wrote $W/xref.md and $W/xref.json"
}

# `460`: the second kernel. OpenAI's comparator ran with `enable_nanoda: false`.
LEAN4EXPORT_TAG=v4.34.0   # 076e8e57707e813375e8f9da8bf989799ace9680, run on toolchain v4.34.1
NANODA_COMMIT=7aa17cf6d5aca6a298db935f5a317076db2d1e25
beal_check() {
  local T="$W/tools"; mkdir -p "$T/export"
  # 1. Lean's own C++ kernel, replaying every imported constant into a fresh environment (a replay, not independent).
  ( cd "$W/oai-beal" && time lake env leanchecker --fresh OAI.NumberTheory.Beal.GCD ) && echo "leanchecker --fresh: ok"
  # 2. An independent kernel: lean4export to nanoda_lib (Rust).
  [ -d "$T/lean4export" ] || git clone -q https://github.com/leanprover/lean4export "$T/lean4export"
  git -C "$T/lean4export" checkout -q "$LEAN4EXPORT_TAG"
  cp "$W/oai-beal/lean-toolchain" "$T/lean4export/lean-toolchain"
  ( cd "$T/lean4export" && lake build )
  [ -d "$T/nanoda_lib" ] || git clone -q https://github.com/ammkrn/nanoda_lib "$T/nanoda_lib"
  git -C "$T/nanoda_lib" checkout -q "$NANODA_COMMIT"
  ( cd "$T/nanoda_lib" && cargo build --release -q )
  ( cd "$W/oai-beal" && lake env "$T/lean4export/.lake/build/bin/lean4export" OAI.NumberTheory.Beal.GCD -- \
      BealConjecture.beal_conjecture BealConjecture.bealConjecture \
      OAI.NumberTheory.Beal.conjecture OAI.NumberTheory.Beal.Spectral.inequality ) > "$T/export/beal.ndjson"
  cat > "$T/export/nanoda-beal.json" <<EOF2
{ "export_file_path": "$T/export/beal.ndjson", "use_stdin": false,
  "num_threads": $(nproc), "stack_size_bytes": 1073741824,
  "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
  "unpermitted_axiom_hard_error": true, "nat_extension": true, "string_extension": true,
  "pp_declars": ["BealConjecture.bealConjecture", "BealConjecture.beal_conjecture"],
  "pp_to_stdout": true, "print_success_message": true }
EOF2
  "$T/nanoda_lib/target/release/nanoda_bin" "$T/export/nanoda-beal.json" | tee "$T/export/nanoda.log"
  # nanoda prints "Checked 0 declarations" on an empty export, so require a real count.
  grep -qE '^Checked [1-9][0-9]{4,} declarations with no errors' "$T/export/nanoda.log" && echo "nanoda: ok"
}

case "${1:-all}" in
  fetch) fetch ;; slice) slice ;; build) build ;; beal) beal ;; beal_check) beal_check ;; index) index ;; xref) xref ;;
  all) fetch; slice; index; xref ;;
  *) sed -n 2,13p "$0"; exit 2 ;;
esac
