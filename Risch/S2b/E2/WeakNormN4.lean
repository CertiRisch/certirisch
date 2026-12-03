import Risch.Exp.Spec.WeakNormTotal
import Risch.S2b.PosIntRoots
import Risch.Const.TotalK

/-!
# ADR 0051 (S2b), stage E2-c: N4, the weak normalizer's `r₀` over `K₀`

* `weakNormEvForGK_r0_eval_zero` (**N4, signed** in ADR 0051's B-S7 goals; moved from the E1b
  draft's Part 6, text unchanged): the weak normalizer's `r₀ ∈ K₀[z]` has a nonzero constant term,
  so `posIntRoots`' completeness (`PosIntRootsLawful.complete`) applies to it. As `ℚ`'s
  `Good.eval_zero`: a root `0` of `r₀` would make `a` and `d₁` not coprime (`goodC_of`, no reader);
  the reader enters only through `r₀ = monic(gcd)` read into `K₀` (`hlift`, `hread`), and a failed
  read gives `r₀ = 1`.
* `posIntRootsK_nodup`, `opsLawful_span`: `dyn`'s readers (`ExpOps.span`) satisfy the weak
  normalizer's reader hypotheses (`WN.OpsLawful`) when every constant of `K` is a `K₀`-constant.
-/

namespace Risch.S2b

open Risch Risch.Run Risch.Exp Risch.S2 Polynomial
open scoped Differential

set_option linter.unusedSectionVars false

local notation "τ" => CompPoly.CPolynomial.toPoly

variable {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀]

section N4
variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [Differential K]

/-- **N4 (signed in ADR 0051, B-S7's goals; moved from the E1b draft, E2-c).** The weak normalizer's
`r₀` has a nonzero constant term. -/
theorem weakNormEvForGK_r0_eval_zero [FastResultant K] (ι : K₀ →+* K) (ops : ExpOps K₀ K)
    (hlift : ops.liftP = CompPoly.CPolynomial.mapRingHom ι)
    (hread : ∀ (R : Poly K) (r : Poly K₀), ops.readMonic R = some r →
      ops.liftP r = CompPoly.CPolynomial.C R.leadingCoeff⁻¹ * R)
    (tp : Poly K) (split : Poly K → SplitEvX K)
    (hsplit : ∀ d : Poly K, d ≠ 0 → (split d).check tp d = true) (f : Frac K) :
    (CompPoly.CPolynomial.toPoly (weakNormEvForGK ops tp split f).r₀).eval 0 ≠ 0 := by
  -- the generic lemmas carry an unused `ToRat K` (their section's); any instance serves
  letI : Risch.Run.ToRat K := ⟨fun _ => none⟩
  have hC := Risch.Exp.WN.goodC_of tp split ops hsplit f
  set e := weakNormEvForGK ops tp split f with he
  have hr₀ : e.r₀ = (ops.readMonic (gcdWit e.rs.qa (dz e.rs.qa)).g).getD 1 := rfl
  set gk := gcdWit e.rs.qa (dz e.rs.qa) with hgk
  have hr0 : τ (Risch.Exp.WN.resG tp e) ≠ 0 := hC.res_ne
  obtain ⟨R1, -, -⟩ := hC.rsc
  have hqa0 : e.rs.qa ≠ 0 := fun h0 =>
    hr0 (by rw [R1, h0, CompPoly.CPolynomial.toPoly_zero, mul_zero])
  have hgkm : gk.g.leadingCoeff = 1 := gcdWit_monic _ _ (Or.inl hqa0)
  obtain ⟨K1, -, -⟩ := Risch.Exp.WN.gcdWit_tp e.rs.qa (dz e.rs.qa)
  rw [hr₀]
  cases hrd : ops.readMonic gk.g with
  | none => simp [CompPoly.CPolynomial.toPoly_one]
  | some r =>
    simp only [Option.getD_some]
    intro h0
    rw [← coeff_zero_eq_eval_zero] at h0
    have hl := hread _ _ hrd
    rw [hgkm, inv_one, hlift] at hl
    have h1 := congrArg CompPoly.CPolynomial.toPoly hl
    rw [CompPoly.CPolynomial.toPoly_mapRingHom, CompPoly.CPolynomial.toPoly_mul,
      CompPoly.CPolynomial.C_toPoly, map_one, one_mul] at h1
    have h2 : (τ gk.g).coeff 0 = 0 := by rw [← h1, coeff_map, h0, map_zero]
    have h3 : (τ e.rs.qa).eval 0 = 0 := by
      rw [← coeff_zero_eq_eval_zero, K1, mul_coeff_zero, h2, zero_mul]
    have h4 : (τ (Risch.Exp.WN.resG tp e)).eval 0 = 0 := by rw [R1, eval_mul, h3, mul_zero]
    rw [hC.res] at h4
    have h5 := (Risch.Exp.WN.eval_monoRTResultant_eq_zero_iff (τ tp) (τ e.a) (τ e.g2.qa)
      hC.d1ne 0).mp h4
    simp only [map_zero, zero_mul, sub_zero] at h5
    exact h5 hC.cop.symm

end N4

section Span
variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [Differential K]

/-- `posIntRootsK` lists each root once. -/
theorem posIntRootsK_nodup (g : Poly K₀) : (posIntRootsK g).Nodup := by
  unfold posIntRootsK
  split
  · exact List.nodup_nil
  · refine List.nodup_range.filterMap ?_
    intro a a' b ha ha'
    have e1 : b = ((a + 1 : ℕ) : ℚ) := by split_ifs at ha <;> simp_all
    have e2 : b = ((a' + 1 : ℕ) : ℚ) := by split_ifs at ha' <;> simp_all
    have := Nat.cast_injective (R := ℚ) (e1.symm.trans e2)
    omega

/-- **`dyn`'s readers satisfy the weak normalizer's reader hypotheses** along `ι`, when every
constant of `K` is a `K₀`-constant (at a regular level: `IsRegularTowerK`). -/
theorem opsLawful_span [ToConst K₀ K] (ι : K₀ →+* K) (hl : ToConstLawful K₀ K ι)
    (hconst : ∀ x : K, x′ = 0 → ∃ c : K₀, x = ι c) :
    Risch.Exp.WN.OpsLawful (ExpOps.span K₀ K ι) ι where
  lift := rfl
  read R r h := readMonicK_spec hl R r h
  readConst R hR hc := readMonicK_isSome_of hl R fun i _ => by
    obtain ⟨c, hc'⟩ := hconst _ (hc i)
    exact ⟨c, by rw [hR, div_one, hc']⟩
  posInt g := noPosIntRootK_iff g
  complete g h0 n hn hr := posIntRootsK_complete g h0 n hn hr
  nodup g := posIntRootsK_nodup g

end Span

end Risch.S2b
