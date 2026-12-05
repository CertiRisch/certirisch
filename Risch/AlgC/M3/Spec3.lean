import Risch.G5.K.RedSpec

/-!
# ADR 0060 stage S4: D-S1 at the affine points without `gcd(n, deg f) = 1`

Milestone 2's `ds1_normsσ`, `specialization_branchσ`, `specialization_nonbranchσ` (and the two simple-root
lemmas) read `gcd(n, deg f) = 1` only for `1 ≤ deg f`; here they take `1 ≤ deg f` (`_d1`). Statements of
milestone 2 unchanged. The point at infinity is K1's own (D-S1 at `.inr ū`, on the auxiliary curve).
-/

set_option linter.unusedSectionVars false

namespace Risch.G5.K

open Polynomial Risch.GC Risch.GC.K CompPoly Valued

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

section Service

variable (R : DegOnePrime K) [Fact R.p.Prime] {σ₀ : K →+* ℚ_[R.p]}

local notation "𝕂" => PadicAlgCl R.p

/-- **`f̄` has a simple root** at a good service prime with `1 ≤ deg f`. -/
theorem exists_simple_root_redσ_d1 (hR : R.Realizes σ₀) {n : ℕ} {f : Poly K} {gw : GoodWK K}
    (h : goodRed5K R n f gw = true) (hd1 : 1 ≤ f.natDegree) :
    ∃ a : 𝓀[𝕂], X - C a ∣ redPolyσ σ₀ (CPolynomial.toPoly f) ∧
      ¬ (X - C a) ^ 2 ∣ redPolyσ σ₀ (CPolynomial.toPoly f) := by
  obtain ⟨hmod, hf, hs, ht, hlc, hb⟩ := goodRed5_unpackK R h
  have hfi := qInt_toPolyσ R hR f hf
  have hsi := qInt_toPolyσ R hR gw.s hs
  have hti := qInt_toPolyσ R hR gw.t ht
  have hB := congrArg (redPolyσ σ₀) (bezout_toPolyK hb)
  rw [redPoly_addσ (qInt_mulσ hsi hfi) (qInt_mulσ hti (qInt_derivativeσ hfi)), redPoly_mulσ hsi hfi,
    redPoly_mulσ hti (qInt_derivativeσ hfi), redPoly_derivativeσ hfi, redPoly_oneσ] at hB
  refine G5.exists_simple_root _ _ _ hB ?_
  have hn2 := two_le_of_mod n hmod
  have hlc' : pUnitK R ((CPolynomial.toPoly f).coeff (CPolynomial.toPoly f).natDegree) = true := by
    rw [← CPolynomial.natDegree_toPoly, ← CPolynomial.coeff_toPoly]; exact hlc
  have := natDegree_redPoly_geσ R hR _ hlc'
  rw [← CPolynomial.natDegree_toPoly] at this
  omega

/-- **`f` has a simple root over `𝕂`** (through `embσ σ₀`) at a good service prime with
`gcd(n, deg f) = 1`. -/
theorem exists_simple_root_Kσ_d1 {n : ℕ} {f : Poly K} {gw : GoodWK K} (σ₀ : K →+* ℚ_[R.p])
    (h : goodRed5K R n f gw = true) (hd1 : 1 ≤ f.natDegree) :
    ∃ a : 𝕂, X - C a ∣ toKKσ (embσ σ₀) (CPolynomial.toPoly f) ∧
      ¬ (X - C a) ^ 2 ∣ toKKσ (embσ σ₀) (CPolynomial.toPoly f) := by
  obtain ⟨hmod, -, -, -, -, hb⟩ := goodRed5_unpackK R h
  have hB := congrArg (toKKσ (embσ σ₀)) (bezout_toPolyK hb)
  simp only [toKKσ, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one] at hB
  rw [← derivative_map] at hB
  refine G5.exists_simple_root _ _ _ hB ?_
  have hn2 := two_le_of_mod n hmod
  rw [toKKσ, natDegree_map, ← CPolynomial.natDegree_toPoly]
  exact hd1

end Service

end Risch.G5.K

namespace Risch.G5.K

open Polynomial Risch.GC Risch.GC.K CompPoly Valued Risch.JacK

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

section DS1

variable (R : DegOnePrime K) [Fact R.p.Prime] {σ₀ : K →+* ℚ_[R.p]} (hR : R.Realizes σ₀)

local notation "𝕂" => PadicAlgCl R.p

variable {n : ℕ} {f : Poly K} {gw : GoodWK K} (hgood : goodRed5K R n f gw = true)
  (hd1 : 1 ≤ f.natDegree) (b : Fin n → Polynomial K)
  (hb : ∀ k i, pIntK R ((b k).coeff i) = true) (hb0 : ∃ k i, pUnitK R ((b k).coeff i) = true)
include hR hgood hd1 hb hb0

/-- The norms over `𝕂` and over `k` are nonzero, and the second is the reduction of the first. -/
lemma ds1_normsσ_d1 :
    G5.nrmK n (toKKσ (embσ σ₀) (CPolynomial.toPoly f)) (fun k => toKKσ (embσ σ₀) (b k)) ≠ 0 ∧
      G5.nrmK n (redPolyσ σ₀ (CPolynomial.toPoly f)) (fun k => redPolyσ σ₀ (b k)) ≠ 0 ∧
      redP (G5.nrmK n (toKKσ (embσ σ₀) (CPolynomial.toPoly f)) (fun k => toKKσ (embσ σ₀) (b k))) =
        G5.nrmK n (redPolyσ σ₀ (CPolynomial.toPoly f)) (fun k => redPolyσ σ₀ (b k)) ∧
      IntPoly (G5.nrmK n (toKKσ (embσ σ₀) (CPolynomial.toPoly f)) (fun k => toKKσ (embσ σ₀) (b k))) := by
  obtain ⟨hmod, hf, -, -, -, -⟩ := goodRed5_unpackK R hgood
  have hn1 : 1 ≤ n := by have := G5.two_le_of_mod n hmod; omega
  have hfi := qInt_toPolyσ R hR f hf
  have hbi : ∀ k, QIntσ σ₀ (b k) := fun k => qInt_of_pIntσ R hR _ (hb k)
  obtain ⟨a, ha, ha2⟩ := exists_simple_root_Kσ_d1 R σ₀ hgood hd1
  obtain ⟨ab, hab, hab2⟩ := exists_simple_root_redσ_d1 R hR hgood hd1
  exact ⟨G5.nrmK_ne_zero n hn1 _ a ha ha2 _ (toKK_ne_zero_of_pUnitσ R hR b hb0),
    G5.nrmK_ne_zero n hn1 _ ab hab hab2 _ (redPoly_ne_zero_of_pUnitσ R hR b hb0),
    redP_nrmKσ σ₀ n _ hfi b hbi, intPoly_nrmKσ σ₀ n _ hfi b hbi⟩

/-- **D-S1 at a branch point `(ξ̄, 0)` of `C̄`.** -/
theorem specialization_branchσ_d1 (ξb : 𝓀[𝕂])
    (hPb : G5.onCurveK n (redPolyσ σ₀ (CPolynomial.toPoly f)) (some (ξb, 0))) :
    G5.ordK n (redPolyσ σ₀ (CPolynomial.toPoly f)) (fun k => redPolyσ σ₀ (b k)) (some (ξb, 0)) =
      ∑ᶠ (P : G5.PtK 𝕂) (_ : G5.onCurveK n (toKKσ (embσ σ₀) (CPolynomial.toPoly f)) P ∧
          G5.redPt P = some (ξb, 0)),
        G5.ordK n (toKKσ (embσ σ₀) (CPolynomial.toPoly f)) (fun k => toKKσ (embσ σ₀) (b k)) P := by
  classical
  obtain ⟨hmod, hf, -, -, -, -⟩ := goodRed5_unpackK R hgood
  have hn1 : 1 ≤ n := by have := G5.two_le_of_mod n hmod; omega
  have hfi := qInt_toPolyσ R hR f hf
  obtain ⟨hN, hNb, hred, hNi⟩ := ds1_normsσ_d1 R hR hgood hd1 b hb hb0
  set F := toKKσ (embσ σ₀) (CPolynomial.toPoly f)
  set N := G5.nrmK n F (fun k => toKKσ (embσ σ₀) (b k))
  have hFi : IntPoly F := intPoly_toKKσ σ₀ _ hfi
  have hFb : (redPolyσ σ₀ (CPolynomial.toPoly f)).eval ξb = 0 := by
    have := hPb; simp only [G5.onCurveK] at this; rw [← this, zero_pow (by omega)]
  have hcond : ∀ ξ η : 𝕂, (G5.onCurveK n F (some (ξ, η)) ∧ G5.redPt (some (ξ, η)) = some (ξb, 0)) ↔
      (η ^ n = F.eval ξ ∧ (‖ξ‖ ≤ 1 ∧ rd ξ = ξb)) := by
    intro ξ η
    simp only [G5.onCurveK, G5.redPt]
    constructor
    · rintro ⟨hη, h⟩
      split_ifs at h with hξ
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        exact ⟨hη, hξ, h.1⟩
    · rintro ⟨hη, hξ, hrd⟩
      refine ⟨hη, ?_⟩
      rw [if_pos hξ]
      have hev : rd (F.eval ξ) = 0 := by
        rw [rd_eval hFi hξ, hrd]; exact hFb
      have hFξ : ‖F.eval ξ‖ < 1 := (rd_eq_zero_iff (norm_eval_le_one hFi hξ)).1 hev
      have hη1 : ‖η‖ < 1 := by
        rw [← hη, norm_pow] at hFξ
        exact (pow_lt_one_iff_of_nonneg (norm_nonneg _) (by omega)).1 hFξ
      rw [(rd_eq_zero_iff hη1.le).2 hη1, hrd]
  rw [G5.finsum_fullFibres n (G5.natCast_ne_zero_K n hmod) F _ hN _ (fun ξ => ‖ξ‖ ≤ 1 ∧ rd ξ = ξb) hcond,
    if_neg (by simp [G5.redPt]), zero_add, G5.ordK_branch_eq n _ _ ξb hNb, ← hred,
    G5.rootMultiplicity_redP N hNi (by rw [hred]; exact hNb)]
  simp only [finRoots, Multiset.filter_filter]
  congr 3
  exact Multiset.filter_congr fun a _ => and_comm


end DS1

section DS1b

open Polynomial Valued Risch.GC Risch.GC.K CompPoly Risch.JacK Risch.JacK.Unram


variable (R : DegOnePrime K) [hp : Fact R.p.Prime] {σ₀ : K →+* ℚ_[R.p]} (hR : R.Realizes σ₀)

local notation "𝕂" => PadicAlgCl R.p
local notation "ψ" => algebraMap ℤ_[R.p] (PadicAlgCl R.p)
local notation "red" => (PadicInt.toZMod : ℤ_[R.p] →+* ZMod R.p)

variable {n : ℕ} {f : Poly K} {gw : GoodWK K} (hgood : goodRed5K R n f gw = true)
  (hd1 : 1 ≤ f.natDegree) (b : Fin n → Polynomial K)
  (hb : ∀ k i, pIntK R ((b k).coeff i) = true) (hb0 : ∃ k i, pUnitK R ((b k).coeff i) = true)
include hR hgood hd1 hb hb0

/-- **D-S1 at a non-branch point `(ξ̄, η̄)`, `η̄ ≠ 0`.** -/
theorem specialization_nonbranchσ_d1 (ξb ηb : 𝓀[𝕂]) (hηb : ηb ≠ 0)
    (hPb : G5.onCurveK n (redPolyσ σ₀ (CPolynomial.toPoly f)) (some (ξb, ηb))) :
    G5.ordK n (redPolyσ σ₀ (CPolynomial.toPoly f)) (fun k => redPolyσ σ₀ (b k)) (some (ξb, ηb)) =
      ∑ᶠ (P : G5.PtK 𝕂) (_ : G5.onCurveK n (toKKσ (embσ σ₀) (CPolynomial.toPoly f)) P ∧
          G5.redPt P = some (ξb, ηb)),
        G5.ordK n (toKKσ (embσ σ₀) (CPolynomial.toPoly f)) (fun k => toKKσ (embσ σ₀) (b k)) P := by
  classical
  obtain ⟨hmod, hf, -, -, -, -⟩ := goodRed5_unpackK R hgood
  have hn1 : 0 < n := by have := two_le_of_mod n hmod; omega
  have hnK := G5.natCast_ne_zero_K (p := R.p) n hmod
  have hnk := G5.natCast_ne_zero_res (p := R.p) n hmod
  have hfi := qInt_toPolyσ R hR f hf
  have hbi : ∀ k, QIntσ σ₀ (b k) := fun k => qInt_of_pIntσ R hR _ (hb k)
  obtain ⟨hN, hNb, hred, hNi⟩ := ds1_normsσ_d1 R hR hgood hd1 b hb hb0
  set fP := CPolynomial.toPoly f
  set F := toKKσ (embσ σ₀) fP
  set Fb := redPolyσ σ₀ fP
  set N := G5.nrmK n F (fun k => toKKσ (embσ σ₀) (b k))
  set Nb := G5.nrmK n Fb (fun k => redPolyσ σ₀ (b k))
  have hFi : IntPoly F := intPoly_toKKσ σ₀ _ hfi
  have hPb' : ηb ^ n = Fb.eval ξb := hPb
  by_cases hroot : Nb.eval ξb = 0
  swap
  · -- both sides vanish
    rw [G5.ordK_eq_zero_of_not_root n hnk Fb _ hNb ξb ηb hPb' hroot]
    symm
    refine finsum_eq_zero_of_forall_eq_zero fun P => ?_
    rw [finsum_eq_if]
    split_ifs with hc
    · obtain ⟨hon, hrd⟩ := hc
      rcases P with _ | ⟨ξ, η⟩
      · simp [G5.redPt] at hrd
      simp only [G5.onCurveK] at hon
      simp only [G5.redPt] at hrd
      split_ifs at hrd with hξ1
      simp only [Option.some.injEq, Prod.mk.injEq] at hrd
      by_contra hne
      have hNξ : N.eval ξ = 0 := by
        by_contra h; exact hne (G5.ordK_eq_zero_of_not_root n hnK F _ hN ξ η hon h)
      apply hroot
      have hpos : 0 < (redP N).rootMultiplicity ξb := by
        rw [G5.rootMultiplicity_redP N hNi (by rw [hred]; exact hNb), Multiset.card_pos_iff_exists_mem]
        exact ⟨ξ, Multiset.mem_filter.2 ⟨Multiset.mem_filter.2 ⟨(mem_roots hN).2 hNξ, hξ1⟩, hrd.1⟩⟩
      rw [hred] at hpos
      exact ((rootMultiplicity_pos hNb).1 hpos)
    · rfl
  -- `ξ̄` and `η̄` are algebraic; lift to a centre over some `𝒪_r`
  set fZ := zLiftσ σ₀ fP hfi
  set bZ : Fin n → ℤ_[R.p][X] := fun k => zLiftσ σ₀ (b k) (hbi k)
  set NZ := (G5.mulMatG n fZ bZ).det
  have hNbZ : Nb = (NZ.map red).map zmodK := nrmK_redPoly_zLiftσ σ₀ n fP hfi b hbi
  have hFbZ : Fb = (fZ.map red).map zmodK := redPoly_zLiftσ σ₀ fP hfi
  have hNZr : NZ.map red ≠ 0 := fun h => hNb (by rw [hNbZ, h, Polynomial.map_zero])
  have hξ := integral_of_root hNZr (by rw [← hNbZ]; exact hroot)
  have hη := G5.integral_nthRoot n hn1 hξ (fZ.map red) (by rw [← hFbZ]; exact hPb')
  obtain ⟨r, G, c, Y, hc, hY, hY0, hYr⟩ :=
    G5.exists_centre_n n hnk fZ hξ hη hηb (by rw [← hFbZ]; exact hPb')
  obtain ⟨ζZ, hζZ, hζr⟩ := G5.exists_primitiveRoot_padic' n hn1 hmod
  have hS := G.intSub
  have hzp_inj : Function.Injective G.zp := fun x y h => by
    have := congrArg (fun z : G.R => (z : 𝕂)) h
    simp only [Gen.coe_zp] at this
    rw [IsScalarTower.algebraMap_eq ℤ_[R.p] ℚ_[R.p] 𝕂] at this
    exact FaithfulSMul.algebraMap_injective ℤ_[R.p] ℚ_[R.p] ((algebraMap ℚ_[R.p] 𝕂).injective this)
  have hrdS : (rdS hS).comp G.zp = zmodK.comp red := RingHom.ext fun z => by
    simp only [RingHom.comp_apply, rdS_apply, Gen.coe_zp, rd_psi]
  have hsub : ∀ Q : ℤ_[R.p][X], (Q.map G.zp).map G.R.subtype = Q.map ψ := fun Q => by
    rw [Polynomial.map_map]; rfl
  have hrd : ∀ Q : ℤ_[R.p][X], (Q.map G.zp).map (rdS hS) = (Q.map red).map zmodK := fun Q => by
    rw [Polynomial.map_map, hrdS, ← Polynomial.map_map]
  have hζ : IsPrimitiveRoot (G.zp ζZ) n := hζZ.map_of_injective hzp_inj
  have hζk : IsPrimitiveRoot (rdS hS (G.zp ζZ)) n := by
    rw [← RingHom.comp_apply, hrdS, RingHom.comp_apply]; exact hζr
  have hFS : (fZ.map G.zp).map G.R.subtype = F := by rw [hsub, zLift_psiσ]
  have hBS : ∀ k, ((bZ k).map G.zp).map G.R.subtype = toKKσ (embσ σ₀) (b k) := fun k => by
    rw [hsub, zLift_psiσ]
  have hFSr : (fZ.map G.zp).map (rdS hS) = Fb := by rw [hrd, hFbZ]
  have hBSr : ∀ k, ((bZ k).map G.zp).map (rdS hS) = redPolyσ σ₀ (b k) := fun k => by
    rw [hrd, redPoly_zLiftσ]
  have hNb' : G5.nrmK n ((fZ.map G.zp).map (rdS hS)) (fun k => ((bZ k).map G.zp).map (rdS hS)) ≠ 0 := by
    simp only [hFSr, hBSr]; exact hNb
  have key := G5.spec_disc hS n hnK hnk (fZ.map G.zp) (fun k => (bZ k).map G.zp) c Y hY hY0
    (G.zp ζZ) hζ hζk hNb'
  have hcξ : rdS hS c = ξb := hc
  have hYη : rdS hS (PowerSeries.constantCoeff Y) = ηb := hYr
  simp only [hFS, hBS, hFSr, hBSr, hcξ, hYη] at key
  exact key


end DS1b

end Risch.G5.K
