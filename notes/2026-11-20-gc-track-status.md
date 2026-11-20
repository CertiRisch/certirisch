# General-curve integration track: status (2026-11-20)

**Scope.** Integration of `g ∈ ℚ(x, y)` on a curve `F(x, y) = 0` irreducible over `ℚ`, with a checked
support (listed fibres and places), by ADRs 0029, 0032, 0035 and 0043, and the torsion question by
G5 (ADR 0038). Pointers only; the ADRs hold the statements and build records.

## On `main`

| ADR | what it decides | on `main` |
|---|---|---|
| 0029 (G3, G4; amendment 1, G4c) | divisors on witnessed supports, `L(D)` by certified bases, reduced representatives in `Pic⁰`, principal divisors (`checkPrin`); the constant field of every checked curve is `ℚ` | `178d861c`, `f60face9` |
| 0032 (GI1–GI4) | residue-free integration: Hermite reduction on G1's integral basis, residues by the nilpotency witness, the `L(D∞)` decision; `integral` / `notElementary`; amendment A1 (`GReal.deg`) | `f93ab108` |
| 0035 (GI5a) | rational residues: read off the place witnesses, each log term certified by an exhibited principal multiple, the remainder through GI1–GI4; `notElementary` only with the whole log part exhibited | `4e4c9f03` |
| 0038 (G5, amendments C–G) | torsion of a degree-0 divisor on a superelliptic curve `yⁿ = f` by one `p`-adic disc; C5-S1 total for the enumeration producer | `353872ed`; `notes/2026-11-20-g5-status.md` |
| 0043 (GI5b) | number-field residues: a wrapper around GI5a acting on `residuesIrrational`; root terms `(1/e)·Σ_{R(α)=0} α·log u(α)` (`R` squarefree, `u` with a checked inverse over `ℚ[z]/(R)`), the trace over `ℚ` by power sums, the remainder by ADR 0032's run; residue-level canonicity | GATE-MERGE (record GATE-RECORD) |

**What the track answers.** For `g` with a checked support:
- residue-free: `integral` or `notElementary` (ADR 0032);
- rational residues: `integral` / `notElementary` when the producer exhibits the log part (ADR 0035);
- irrational residues: the same with root terms (ADR 0043); `notElementary` only with the whole log
  part exhibited;
- otherwise `logPartUnproved`, citing `g`'s residues at the listed places, which is G5's torsion
  question. ADR 0043's `logPartUnproved` does not distinguish a producer failure from a log part
  that does not exist.

## Open

1. **Plane-curve G5** (`~/scratch/spike-g5general/REPORT.md`, 2026-11-19). Theorem K′ held
   numerically on every smooth plane quartic tested. A G5 for them needs Hensel factorization over
   `ℤ_p⟦t⟧` with per-factor norms, normality of `ℚ[x, y]/(F)` for smooth affine `F`, Euler's trace
   formula, and a smoothness certificate for `F̄`. Check (i) reads both coordinates (two coordinate
   norms; to be confirmed in review). The producer may choose `A`'s parameter and the line through
   `A`, checked by the checker. Singular plane models need Newton–Puiseux. The lead's provisional
   answers: this route, after G5c.
2. **Dropping unused hypotheses** (statements keep their signed text until an amendment):
   - G5 (`notes/2026-11-20-g5-status.md`): E-S1 `riemann_core` (`hF`), E-S4 `redDiv_frob` (`hgcd`,
     `hm`), G-S3b `checkFibre_rep` (`hf`, `hgw`), G-S4 `exists_placeW_disc` (`hgcd`), G-S5
     `witnessExt_holds` (`hgcd`, `hyA`); P4 `lemmaS5` (`hDA`, `hN`) is kept by the lead's decision.
   - ADR 0035: GI5-S9b's `hb` (the same witnesses over `∞`), not known to be needed (F-1).
   - ADR 0032: `GReal.deg` (amendment A1), droppable with regular-extension theory (follow-up (a)).
3. **No consumer of G5's answer.** `logPartUnproved` cites the torsion question, but no wrapper turns
   a G5 non-torsion certificate into `notElementary` on a general curve. ADR 0033's N5 waits for
   such a consumer.
4. **Producers.** GI5a's F-3 (a Riemann–Roch search for principal multiples); GI5b's curve-level
   root terms (an inverse via a norm) are hand-written in the tests only; a practical G5 producer is
   out of scope (ADR 0038 amendment C, L-1).
5. **Routing.** No Lean entry point routes to `rischGC`, `rischGC5` or `rischGC5b` (ADR 0032: "Routing is a follow-up ADR, with the source front end").
6. **Smaller follow-ups.** GI5a F-1 (residue invariance under reparametrization) and F-2 (the
   spike's degree-8 residue fields). GI5b's completeness: the equivariant-section construction
   (ADR 0043, open question 1) is argued, not formalized; GI5b claims no completeness.
