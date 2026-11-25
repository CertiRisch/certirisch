#!/usr/bin/env bash
# Self-test of scripts/ci_local/host_packages.sh (CLAUDE.md rule 9): identical manifests → symlink;
# differing → no symlink, "fetched"; a missing manifest or a missing packages directory → "fetched".
HERE="$(cd "$(dirname "$(readlink -f "$0")")" && pwd)"
T="$(mktemp -d "${HOME}/scratch/test_host_packages.XXXXXX")"
trap 'rm -rf "$T"' EXIT
fails=0
check() { if [ "$2" = "$3" ]; then echo "ok   $1"; else echo "FAIL $1: got '$2', want '$3'"; fails=$((fails + 1)); fi; }
mk() { mkdir -p "$1"; printf '%s' "$2" >"$1/lake-manifest.json"; }
mk "$T/src" '{"packages": [1]}'; mkdir -p "$T/src/.lake/packages/mathlib"
# 1. identical: a symlink to the source's packages
mk "$T/c1" '{"packages": [1]}'
out=$(bash "$HERE/host_packages.sh" "$T/src" "$T/c1")
check "identical manifests: symlinked" "$(readlink "$T/c1/.lake/packages")" "$T/src/.lake/packages"
check "identical manifests: said" "${out%% *}" "symlinked"
# 2. differing by one byte (a trailing newline): no symlink, fetched
mk "$T/c2" '{"packages": [1]}
'
out=$(bash "$HERE/host_packages.sh" "$T/src" "$T/c2")
check "differing manifests: no .lake" "$([ -e "$T/c2/.lake" ] && echo yes || echo no)" "no"
check "differing manifests: said" "$out" "fetched by lake ($T/src/lake-manifest.json differs from the commit's)"
# 3. the clone has no manifest
mkdir -p "$T/c3"
out=$(bash "$HERE/host_packages.sh" "$T/src" "$T/c3")
check "clone manifest missing: fetched" "${out%% (*}" "fetched by lake"
check "clone manifest missing: no .lake" "$([ -e "$T/c3/.lake" ] && echo yes || echo no)" "no"
# 4. the source has no packages directory
mk "$T/src2" '{"packages": [1]}'; mk "$T/c4" '{"packages": [1]}'
out=$(bash "$HERE/host_packages.sh" "$T/src2" "$T/c4")
check "no source packages: fetched" "$out" "fetched by lake (no $T/src2/.lake/packages)"
check "no source packages: no .lake" "$([ -e "$T/c4/.lake" ] && echo yes || echo no)" "no"
echo "test_host_packages: $([ $fails -eq 0 ] && echo 'all cases ok' || echo "$fails failed")"
exit $((fails > 0))
