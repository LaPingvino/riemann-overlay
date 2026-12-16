#!/usr/bin/env bash
# Rebuild the side-by-side workspace (~/riemann-trees) from trees.json.
#
#   tools/trees.sh fetch    clone/download every tree, verify pins and hashes
#   tools/trees.sh slice    cut OpenAI's ERH cone to a Mathlib-only package (tools/oai_slice.py)
#   tools/trees.sh build    lake build the slice and print its axioms (needs elan; ~10 min, ~24 GB)
#   tools/trees.sh index    per-declaration index of every tree (tools/explorer -index)
#   tools/trees.sh xref     cross-reference the indexes (tools/xref.py) -> $W/xref.md, $W/xref.json
#   tools/trees.sh all      fetch slice index xref (build is left out: it is the slow one)
#
# Every step is idempotent and reads only; nothing is written into this repository.
# Hashes come from COMPARISON.md §7 (Alpöge) and the commits in trees.json.
set -euo pipefail
REPO="$(cd "$(dirname "$0")/.." && pwd)"
W="${RIEMANN_TREES:-$HOME/riemann-trees}"
OAI_COMMIT=0a7d702ba75db81ba09de7600adeefcd637588c1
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

case "${1:-all}" in
  fetch) fetch ;; slice) slice ;; build) build ;; index) index ;; xref) xref ;;
  all) fetch; slice; index; xref ;;
  *) sed -n 2,12p "$0"; exit 2 ;;
esac
