# Lemma I (torsion injects under good reduction in residue characteristic 0): a scoping note

> **Scratch scoping** (2026-11-15; ARCHITECTURE.md v2 §3.1, decision 3 item (iii)). No Lean was
> written for lemma I. *Our reading* marks this spike's interpretation; *unverified* marks a citation
> not checked against a source.

## 1. What it is for

GAP-2's decision with one good rational `x₀` (ARCHITECTURE.md §3.1):
- **non-torsion:** `D₀` non-torsion ⇒ `D` non-torsion. This needs only **lemma S**, that
  specialization is a homomorphism.
- **torsion:** `D₀` of order `m` ⇒ (`D` torsion ⟺ `mD` principal over `k`). The "⟸" direction is
  trivial. The "⟹" direction is **lemma I**: if `D` is torsion, its order equals `D₀`'s, so
  `mD ~ 0`.

**Where lemma I is not needed:**
- **C1 (isotrivial):** item (i) (`isotrivial.py`) reduces `D` *exactly* to a constant point `Q₀`,
  by a principal-divisor witness checked over `k`. Torsion of `D` is then torsion of `Q₀` over ℚ.
  Neither lemma S nor lemma I is involved.
- **The dovetail** (decision-3 spike): alternate specialization certificates with torsion witnesses
  `n` checked over `k`. It is sound with lemma S alone, but its *termination* needs Mazur's bound
  (genus 1, *unverified*) or lemma I.

So lemma I matters for:
- **C2** (non-isotrivial), whenever `D` is torsion;
- **any totality or `unknown`-iff statement** about GAP-2. The lead's decision (2026-11-15)
  requires canonical witnesses there; lemma I gives *termination*, and canonicity is separate.

## 2. Statement and source

**Silverman, AEC, Prop. VII.3.1** (printed p.192; read in the PDF's text layer, 2026-11-15).
- **The setting:** `K` is complete with respect to a discrete valuation, with perfect residue field
  `k`; `m ≥ 1` is relatively prime to `char(k)`.
- **(a)** `E₁(K)` has no nontrivial points of order `m`.
- **(b)** If the reduced curve `Ẽ/k` is nonsingular, the reduction map `E(K)[m] → Ẽ(k)` is
  injective.
- **The proof** goes through the formal group, IV.3.2(b): `[m]` is an automorphism of `F(M)` when
  `m ∈ R*`.

**For us** (*our reading*):
- `K = ℚ((x − x₀))`, the completion of `ℚ(x)` at the place `x = x₀`, with residue field `ℚ`
  (characteristic 0, perfect). So **every** `m` qualifies.
- `E(ℚ(x)) ⊆ E(K)`, so torsion of `E(ℚ(x))` injects into `Ẽ(ℚ)` at every good `x₀`.
- For Jacobians of higher genus, the same holds through the formal group of the Jacobian. It is
  not in AEC; Serre–Tate is the general source (*unverified*).

## 3. Route in Lean: generalize the project's own kernel lemma

**The model.** ADR 0020's `kernel_torsion_free` (`Risch/Tor/Kernel.lean`, 640 lines; AEC VII.3.4,
here proved elementarily) proves "(a) for `E₁(ℚ_p)`, `p` odd" with norms only:
- **(the error is cubic):** `‖τ(P₁ + P₂) − τ(P₁) − τ(P₂)‖ ≤ max(‖τ(P₁)‖, ‖τ(P₂)‖)³` on `E₁`, with
  `τ = −x/y`;
- **(no torsion):** a point `Q ∈ E₁ \ {0}` of prime order `ℓ` gives `‖ℓ‖·‖τ(Q)‖ ≤ ‖τ(Q)‖³`. With
  `‖ℓ‖ ≥ p⁻¹` and `‖τ(Q)‖² ≤ p⁻²`, that is a contradiction;
- `p ≠ 2` is used once, in the tangent case (`‖2‖ = 1`).

**In residue characteristic 0 both uses get easier** (*our reading*):
- `‖ℓ‖ = 1` for every nonzero integer `ℓ`, so the no-torsion step is `‖τ‖ ≤ ‖τ‖³` with `‖τ‖ < 1`,
  which gives `τ = 0` at once;
- the tangent case's `‖2‖ = 1` is automatic.

**The work:**

| piece | content | Mathlib (checked by `#check`, `spec/ChecksI.lean`) | estimate (*our guess*) |
|---|---|---|---|
| I1 | `Kernel.lean` restated over an abstract `[NormedField K] [IsUltrametricDist K]` with "`‖(ℓ : K)‖ = 1` for `ℓ` prime to the residue characteristic" (or `= 1` for all `ℓ ≠ 0`). Its 640 lines are norm algebra over `ℚ_[p]`; the `ℚ_p`-specific steps are `Padic.norm_int_le_one`, `norm_prime_ge` and `norm_two` | `IsUltrametricDist` | 300–700 (mostly mechanical) |
| I2 | ℚ(x) (or its completion) as such a normed field at `x = x₀`: the `(x − x₀)`-adic valuation, a rank-one instance, and the induced norm; integers have norm 1 because they are units at the place | `IsDedekindDomain.HeightOneSpectrum.valuation`, `adicCompletion`, `Valued.toNormedField` (needs `Valuation.RankOne`), `LaurentSeries` | 300–1,200 (the rank-one instance and norm API on `RatFunc ℚ` are the unknowns) |
| I3 | reduction of points at `x₀`: on an integral model, `Q₀ = O` ⟺ `‖x(Q)‖ > 1` (`E₁`), shared with **lemma S** (the homomorphism) | `WeierstrassCurve.Affine.Point` | with lemma S: 800–2,000 |
| I4 | the decision lemma: `D₀` of order `m` and `mD` not principal ⇒ `D` non-torsion (from I1 + S); `mD` principal over `k` is an O11 question (Cantor or `L(D)` over ℚ(x), ARCHITECTURE.md §4.2 S5) | — | 200–400 |
| I5 (genus ≥ 2) | the Jacobian version. Route: ADR 0023's "tiny Abel" disc calculus (`kernel_padic`, about 1,000 lines with its helpers), restated over `ℚ[[t]]`. In characteristic 0 the formal integrals are exact (no `p`-adic convergence), so it should be *simpler* than the `p`-adic original (*our reading*) | `PowerSeries` | 1,500–3,000 |

**Totals:**
- **genus 1 (I1–I4):** 1,600–4,300 lines, most of it shared with lemma S (I3);
- **genus ≥ 2:** another 1,500–3,000.

These fit inside S5's GAP-2 allowance (3,000–6,000) for genus 1.

## 4. Risks and stop triggers

- **I2 (a norm on ℚ(x) at a finite place) is the main unknown.** If Mathlib's
  `Valued.toNormedField` route needs more than 1,200 lines, do one of:
  - state I1 over the completion `LaurentSeries ℚ` with its own valuation;
  - restate I1 for a `Valuation K ℤₘ₀` directly, avoiding real norms.
- **I1 must keep ADR 0020's statement unchanged.** The ℚ_p lemma becomes an instance of the
  general one. Changing `kernel_torsion_free`'s statement is a signed-off-statement change (ADR
  0020); restating it as a corollary is not.
- **Stop trigger:** I1 not derivable as a generalization, i.e. it needs a second copy of the 640
  lines.

## 5. Recommendation

For S5's first milestone:
- **C1** goes through the isotrivial reduction, which needs no lemma I;
- **C2** goes through specialization with lemma S, plus the dovetail for torsion. That is sound;
  termination is not claimed.

Lemma I (I1–I4) is S5's second milestone. It is needed before any totality or `unknown`-iff
statement for GAP-2.
