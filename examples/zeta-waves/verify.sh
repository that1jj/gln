#!/usr/bin/env bash
# Builds this example and checks it, in one command:
#
#     examples/zeta-waves/verify.sh
#
# Needs Linux, git, curl, which and elan, about 16 GB of memory and 30 GB of free disk. It builds the
# part of the repository that the Riemann hypothesis needs, not all of it. What it builds goes into the
# `.lake` folders; the Lean toolchains and Mathlib's download go where elan and Mathlib keep them. Only
# a run that ends in PASS has passed.
set -euo pipefail
cd -P "$(dirname "${BASH_SOURCE[0]}")"

# Lean 4.37.1 comes with `lake comparator` and the checkers, except that its lean4lean can't read what
# Lean 4.34 exports. So lean4lean is built from its own branch for 4.34, with the exporter it names.
checkers=leanprover/lean4:v4.37.1
lean4lean=https://github.com/digama0/lean4lean
lean4lean_rev=d51e8adaabaaed19d838adbece49757d2a770b3c # arena-v4.34.0
out=$PWD/.lake/verify

step() { printf '\n== %s (%s)\n' "$1" "$(date -u +%H:%M:%S)"; }
fail() { printf '\nFAIL: %s\n' "$1" >&2; exit 1; }
trap 'fail "verify.sh, line $LINENO"' ERR

for tool in git curl which elan; do
  command -v "$tool" > /dev/null || fail "$tool isn't installed"
done
mkdir -p "$out"

step "Versions"
lean --version
echo "Mathlib $(sed -n '/mathlib4"/,/"rev"/s/.*"rev": "\(.*\)".*/\1/p' lake-manifest.json)"
commit=$(git rev-parse HEAD)
echo "this repository $commit, $(git status --porcelain | grep -vc '\.lake/$') files changed or added"
revisions() { sed -n 's/^ *"rev": "\(.*\)",$/\1/p' "$1/lake-manifest.json" | sort; }
cmp -s lean-toolchain ../../lean-toolchain && [ "$(revisions .)" = "$(revisions ../..)" ] ||
  fail "this example and the repository no longer use the same versions"

step "Get Mathlib, already compiled"
# from the top, since Mathlib's own downloader knows only the usual place for packages
(cd ../.. && lake exe cache get) > "$out/cache.log" 2>&1 ||
  { tail -n 20 "$out/cache.log"; fail "Mathlib"; }

step "Build: about 17 minutes on 4 cores, with progress in .lake/verify/build.log"
lake build ZetaWaves ZetaWaves.Challenge > "$out/build.log" 2>&1 ||
  { grep -m 3 -A 20 '^error' "$out/build.log" || tail -n 20 "$out/build.log"; fail "the build"; }
tail -n 1 "$out/build.log"

step "What the theorems rest on"
mapfile -t theorems < <(sed -n '/theorem_names/,/]/s/^ *"\(.*\)",\{0,1\}$/\1/p' comparator.json)
{
  echo 'import ZetaWaves'
  echo 'open Lean in run_cmd logInfo m!"files used from this repository: {
    ((← getEnv).header.moduleNames.filter (`GaussianModel).isPrefixOf).size}"'
  printf '#print axioms %s\n' "${theorems[@]}"
} | lake env lean --stdin

step "Get the checkers"
bin=$(lean "+$checkers" --print-prefix)/bin
git init --quiet .lake/lean4lean
git -C .lake/lean4lean cat-file -e "$lean4lean_rev^{tree}" 2> /dev/null ||
  git -C .lake/lean4lean fetch --quiet --depth 1 "$lean4lean" "$lean4lean_rev"
git -C .lake/lean4lean checkout --quiet "$lean4lean_rev"
toolchain=$(cat lean-toolchain)
(cd .lake/lean4lean && lake "+$toolchain" build --quiet lean4lean lean4export/lean4export)
lean4lean_bin=$PWD/.lake/lean4lean/.lake/build/bin/lean4lean
lean4export_bin=$PWD/.lake/lean4lean/.lake/packages/lean4export/.lake/build/bin/lean4export
{ sed '$d' comparator.json; cat <<END; } > "$out/comparator.json"
  , "external_kernels": {
    "Lean paranoid": ["$bin/leanchecker-paranoid", "--silent", "--from-export"],
    "lean4lean": ["$lean4lean_bin", "--import"],
    "nanoda": ["$bin/nanoda_bin"],
    "con-leche": ["$bin/con-leche"],
    "con-ron": ["$bin/con-ron"]
  }
}
END

step "Export the theorems with everything they use"
# what `lake comparator` asks for: the theorems, the axioms, and the constants Lean's kernel builds in
names=("${theorems[@]}" propext Quot.sound Classical.choice Quot Quot.mk Quot.lift Quot.ind
  Nat.{add,sub,mul,pow,gcd,div,mod,beq,ble,land,lor,xor,shiftLeft,shiftRight} Nat List Char
  Char.ofNat String String.ofList String.mk eagerReduce optParam autoParam semiOutParam outParam)
for module in ZetaWaves.Challenge ZetaWaves; do
  lake env "$lean4export_bin" "$module" -- "${names[@]}" > "$out/$module.ndjson"
done
(cd "$out" && du -h ./*.ndjson)

step "Compare the statements, check the axioms, and replay the proofs in six checker programs"
# Lake runs the checkers in a sandbox made with bubblewrap. Where that can't start, they still run, with
# a warning from Lake.
sandbox=()
bwrap --ro-bind / / --tmpfs /home --tmpfs /root --tmpfs /run/user --tmpfs /tmp --dev /dev --proc /proc \
  --unshare-all true || sandbox=(--inadvisably-no-sandbox)
(cd "$out" && lake "+$checkers" comparator "${sandbox[@]}" \
  --challenge-from-export=ZetaWaves.Challenge.ndjson --solution-from-export=ZetaWaves.ndjson)

step "PASS"
