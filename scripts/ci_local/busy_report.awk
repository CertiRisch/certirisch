# The record's "Busy:" line from a run's host.tsv (scripts/ci_local/host_monitor.py; columns: time,
# host cores, container cores, other cores, other lean/lake processes, MemAvailable GB, other used
# GB, container peak GB, light-job cores, host self-test cores). Other cores exclude light jobs
# (rischlight.slice; lead, 2026-12-08), which ci_local.sh reports on its own line, and the gate's own
# host self-tests (T4, 2026-12-17); this script does not read columns 9 and 10. Run by scripts/ci_local.sh as
#   awk -F'\t' -v nproc=N -f scripts/ci_local/busy_report.awk host.tsv
# Busy: at least 10% of the samples with 2 or more cores in use outside the container. A row with
# no host sample (empty column 2) still carries the container's peak memory. Moved out of
# ci_local.sh unchanged (lead, 2026-11-20), so scripts/ci_local/test_busy_report.sh can check the
# verdict on fixed inputs, independent of the live load.
NR > 1 && $2 == "" { pk = $8 }
NR > 1 && $2 != "" { s++; o += $4; if ($4 >= 2) b++; if ($4 > mo) mo = $4;
    if ($5 > ml) ml = $5; if (ma == "" || $6 < ma) ma = $6; if ($7 > mu) mu = $7; pk = $8 }
END { if (!s) { print "unknown (no samples)"; exit }
      printf "%s: outside the container, mean %.1f / max %.1f busy cores of %d (>= 2 cores in %d of %d samples), up to %d active lean/lake processes, up to %d GB used; min MemAvailable %d GB. Container peak memory %.1f GB",
        (b * 10 >= s ? "yes" : "no"), o / s, mo, nproc, b, s, ml, mu, ma, pk }
