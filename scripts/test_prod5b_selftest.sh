#!/bin/bash
# Self-test of scripts/gc/prod5b_selftest.sh (fullsuite.sh's prod5b step): it must fail, not skip,
# when gp is missing, when gp's version is not exactly 2.17.2, or when the venv python is missing,
# and pass only with gp 2.17.2 and a passing self-test. gp and python are stubs on a private PATH.
set -u
cd "$(dirname "$(readlink -f "$0")")/.." || exit 2
S=scripts/gc/prod5b_selftest.sh
T=$(mktemp -d "${HOME}/scratch/test_prod5b.XXXXXX") || exit 2
trap 'rm -rf "$T"' EXIT
fails=0
# a PATH with only the tools the wrapper needs (no gp)
mkdir -p "$T/base"
for t in bash dirname readlink cat; do ln -s "$(command -v $t)" "$T/base/$t"; done
mkgp() {  # mkgp DIR OUTPUT RC: a gp stub printing OUTPUT for --version-short, exiting RC
  mkdir -p "$1"; printf '#!/bin/bash\n[ "${1:-}" = --version-short ] && printf "%%s\\n" "%s"\nexit %s\n' "$2" "$3" >"$1/gp"
  chmod +x "$1/gp"
}
mkpy() {  # mkpy FILE RC: a python stub recording its arguments, exiting RC
  printf '#!/bin/bash\necho "$*" > "%s.args"\necho "selftest stub ran"\nexit %s\n' "$1" "$2" >"$1"; chmod +x "$1"
}
mkpy "$T/py_ok" 0
mkpy "$T/py_bad" 3
# case NAME WANT_RC WANT_TEXT GPDIR PYTHON
case_() {
  local name=$1 want=$2 text=$3 gpdir=$4 py=$5 out rc
  out=$(PATH="${gpdir:+$gpdir:}$T/base" PROD5B_PYTHON=$py bash "$S" 2>&1); rc=$?
  if [ "$rc" -eq "$want" ] && grep -qF -- "$text" <<<"$out"; then
    echo "ok   $name (exit $rc)"
  else
    echo "FAIL $name: want exit $want and '$text', got exit $rc: $(head -c 300 <<<"$out")"
    fails=$((fails + 1))
  fi
}
mkgp "$T/gp_ok" 2.17.2 0
mkgp "$T/gp_new" 2.17.3 0
mkgp "$T/gp_old" 2.15.4 0
mkgp "$T/gp_long" 2.17.20 0
mkgp "$T/gp_suffix" "2.17.2 (development)" 0
mkgp "$T/gp_err" "" 1
# positive control: gp 2.17.2, the self-test passes
case_ "gp 2.17.2, self-test passes" 0 "selftest stub ran" "$T/gp_ok" "$T/py_ok"
if [ "$(cat "$T/py_ok.args" 2>/dev/null)" = "-I scripts/gc/prod5b.py --selftest" ]; then
  echo "ok   python called as: -I scripts/gc/prod5b.py --selftest"
else
  echo "FAIL python called as: '$(cat "$T/py_ok.args" 2>/dev/null)'"; fails=$((fails + 1))
fi
# negative controls
rm -f "$T/py_ok.args"
case_ "gp missing" 1 "gp is not on PATH" "" "$T/py_ok"
case_ "gp 2.17.3" 1 "version '2.17.3'" "$T/gp_new" "$T/py_ok"
case_ "gp 2.15.4 (noble's)" 1 "version '2.15.4'" "$T/gp_old" "$T/py_ok"
case_ "gp 2.17.20 (prefix match)" 1 "version '2.17.20'" "$T/gp_long" "$T/py_ok"
case_ "gp '2.17.2 (development)'" 1 "needs exactly 2.17.2" "$T/gp_suffix" "$T/py_ok"
case_ "gp --version-short fails" 1 "version ''" "$T/gp_err" "$T/py_ok"
case_ "venv python missing" 1 "no python at" "$T/gp_ok" "$T/no_such_python"
case_ "self-test fails" 3 "exited 3" "$T/gp_ok" "$T/py_bad"
if [ -e "$T/py_ok.args" ]; then
  echo "FAIL the self-test ran in a negative control"; fails=$((fails + 1))
else
  echo "ok   the self-test never ran when gp or python was refused"
fi
if [ "$fails" -eq 0 ]; then echo "test_prod5b_selftest: all cases passed"; exit 0; fi
echo "test_prod5b_selftest: $fails case(s) FAILED"; exit 1
