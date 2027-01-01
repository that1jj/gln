#!/usr/bin/env bash
# What the checks have to refuse. Run it after verify.sh has passed:
#
#     examples/zeta-waves/verification/rejected.sh
#
# Tests 1 to 3 judge a changed copy of ZetaWaves.lean. Lean itself compiles all three, and
# `lake comparator` has to refuse them, each for its own reason. Test 4 changes one line of the
# exported proofs: the Riemann hypothesis keeps its statement and gets another theorem's proof. All six
# checker programs have to refuse that.
set -Eeuo pipefail
cd -P "$(dirname "${BASH_SOURCE[0]}")/.."
verify=$PWD/.lake/verify
out=$PWD/.lake/rejected
lean4export=$PWD/.lake/lean4lean/.lake/packages/lean4export/.lake/build/bin/lean4export
names=(ZetaWaves.wave_no_peak propext Quot.sound Classical.choice Quot Quot.mk Quot.lift Quot.ind
  Nat.{add,sub,mul,pow,gcd,div,mod,beq,ble,land,lor,xor,shiftLeft,shiftRight} Nat List Char
  Char.ofNat String String.ofList String.mk eagerReduce optParam autoParam semiOutParam outParam)
rm -rf "$out"
mkdir -p "$out"

fail() { printf 'FAIL: %s\n' "$1" >&2; exit 1; }
trap 'fail "rejected.sh, line $LINENO"' ERR

# Without its sandbox Lake counts every checker as a refusal, so the sandbox has to work first.
bwrap --ro-bind / / --tmpfs /home --tmpfs /root --tmpfs /run/user --tmpfs /tmp --dev /dev --proc /proc \
  --unshare-all true || fail "bubblewrap is missing or can't make its sandbox here"

# judge CONFIG SOLUTION MESSAGE: `lake comparator` has to refuse the solution, with this message
judge() {
  local status=0
  lake +leanprover/lean4:v4.37.1 comparator --config="$1" --solution-from-export="$2" \
    --challenge-from-export="$verify/ZetaWaves.Challenge.ndjson" > "$out/answer" 2>&1 || status=$?
  grep -E 'kernel (rejected|accepts)|Illegal|do not match|mismatch|def_eq' "$out/answer" |
    awk '!seen[$0]++ {print "   comparator: " substr($0, 1, 130)}'
  echo "   comparator: exit $status"
  if [ "$status" != 1 ] || ! grep -qF "$3" "$out/answer"; then
    fail "not refused, or not for the right reason"
  fi
}

# changed MESSAGE SED...: change ZetaWaves.lean with sed, compile it, and have it judged
changed() {
  local message=$1
  shift
  rm -rf "$out/lean"
  cp -R .lake/build/lib/lean "$out/lean"
  sed "$@" ZetaWaves.lean > "$out/ZetaWaves.lean"
  ! cmp -s ZetaWaves.lean "$out/ZetaWaves.lean" || fail "nothing was changed"
  { diff ZetaWaves.lean "$out/ZetaWaves.lean" || true; } | sed -n 's/^> */   now reads: /p'
  lake env lean -o "$out/lean/ZetaWaves.olean" "$out/ZetaWaves.lean" > "$out/lean.log" 2>&1
  echo "   lean: exit 0"
  LEAN_PATH=$out/lean:$(lake env printenv LEAN_PATH) "$lean4export" ZetaWaves -- "${names[@]}" \
    > "$out/solution.ndjson"
  judge "$out/comparator.json" "$out/solution.ndjson" "$message"
}
sed '/"theorem_names"/,/]/c\  "theorem_names": ["ZetaWaves.wave_no_peak"],' comparator.json > "$out/comparator.json"
proof='wave_tendsto_zero GaussianFoundations.Main.riemann hx hq c'

echo "1. A proof left out"
changed "Illegal axiom detected: 'sorryAx'" "s/$proof/sorry/"

echo "2. The Riemann hypothesis taken from a new axiom"
changed "Illegal axiom detected: 'ZetaWaves.cheat'" \
  -e "s/$proof/wave_tendsto_zero cheat hx hq c/" -e '/^theorem wave_no_peak/i axiom cheat : RiemannHypothesis'

echo "3. Another statement, with its proof left out. The statements are compared first."
changed "Challenge and solution theorem statement do not match: 'ZetaWaves.wave_no_peak'" \
  -e "s/$proof/sorry/" -e '/^theorem wave_no_peak/s/1 < x/2 < x/'

echo "4. Another theorem's proof for the Riemann hypothesis"
export=$verify/ZetaWaves.ndjson
id() { grep -m 1 "\"pre\":$1,\"str\":\"$2\"}" "$export" | sed 's/.*"in":\([0-9]*\).*/\1/'; }
riemann=$(id "$(id "$(id 0 GaussianFoundations)" Main)" riemann)
line=$(grep -n "^{\"thm\".*\"name\":$riemann," "$export" | cut -d: -f1)
other=$(head -n "$((line - 1))" "$export" | grep '^{"thm".*"levelParams":\[\]' | tail -n 1 |
  sed 's/.*"value":\([0-9]*\).*/\1/')
sed "${line}s/\"value\":[0-9]*/\"value\":$other/" "$export" > "$out/forged.ndjson"
echo "   line $line of $(wc -l < "$export")"
for file in "$export" "$out/forged.ndjson"; do sed -n "${line}{s/^/   /p;q}" "$file"; done
judge "$verify/comparator.json" "$out/forged.ndjson" "kernel rejected the solution"
[ "$(grep -c 'kernel rejected the solution' "$out/answer")" = 6 ] || fail "not refused by all six"

rm -rf "$out"
echo "PASS: all four were refused"
