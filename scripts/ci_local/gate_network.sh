# Sourced by scripts/ci_local/gate_merge.sh (and its self-test): the gate's network (the lead, 2026-12-19).
#   gate_network PARENT COMMIT   sets the array GATE_NET to the environment for scripts/ci_local.sh:
# - a CI_LOCAL_NETWORK set by the caller: used as given;
# - CI_LOCAL_FRESH_DOWNLOADS=1: the network (fresh downloads need it), with the reason;
# - lake-manifest.json differs between PARENT and COMMIT: the network, with the reason (a new Mathlib's
#   cache is not in the kept caches, and the container cannot download it without the network);
# - otherwise CI_LOCAL_NETWORK=none: the mirror and the kept caches provide everything, so a step that
#   fetches fails visibly.
# The reason goes to CI_LOCAL_NETWORK_REASON, which ci_local.sh writes on the record's Container line.
gate_network() {
  if [ -n "${CI_LOCAL_NETWORK+set}" ]; then GATE_NET=(CI_LOCAL_NETWORK="$CI_LOCAL_NETWORK")
  elif [ "${CI_LOCAL_FRESH_DOWNLOADS:-0}" = 1 ]; then
    GATE_NET=(CI_LOCAL_NETWORK=default "CI_LOCAL_NETWORK_REASON=CI_LOCAL_FRESH_DOWNLOADS=1 needs it")
  elif ! git diff --quiet "$1" "$2" -- lake-manifest.json; then
    GATE_NET=(CI_LOCAL_NETWORK=default "CI_LOCAL_NETWORK_REASON=lake-manifest.json changed: a new Mathlib cache may be needed")
  else GATE_NET=(CI_LOCAL_NETWORK=none); fi
}
