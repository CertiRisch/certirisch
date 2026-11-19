import Risch.G5.RedDisc

/-!
# G5c milestone 2 (C2f): D-S1, specialization (signed off, ADR 0038 amendment D)

`specialization` (statement verbatim from the ADR's Appendix A): at a good prime (`goodRed5`,
`gcd(n, deg f) = 1`), for a `p`-integral, primitive `Σ bₖ yᵏ`, the order of its reduction at a
point `Pb` of `C̄` is the sum of its orders at the points of `C` over `ℚ̄_p` reducing to `Pb`.

Cases on `Pb`: `∞` (`specialization_inf`), a branch point `(ξ̄, 0)` (`specialization_branch`), and a
non-branch point (`specialization_nonbranch`): if `ξ̄` is not a root of the reduced norm both sides
are `0`; otherwise `ξ̄` and `η̄` are algebraic over `F_p`, the point lifts to a centre and a branch
over some `𝒪_r` (`exists_centre_n`), and `spec_disc` applies.
-/

namespace Risch.G5

open Polynomial Valued Risch.GC CompPoly Risch.JacK Risch.JacK.Unram

variable {p : ℕ} [hp : Fact p.Prime]

local notation "𝕂" => PadicAlgCl p
local notation "ψ" => algebraMap ℤ_[p] (PadicAlgCl p)
local notation "red" => (PadicInt.toZMod : ℤ_[p] →+* ZMod p)

/-- Off the roots of the norm every order on the fibre is `0` (`K` algebraically closed). -/
lemma ordK_eq_zero_of_not_root {K : Type*} [Field K] [IsAlgClosed K] (n : ℕ) (hn : (n : K) ≠ 0)
    (F : K[X]) (b : Fin n → K[X]) (hN : nrmK n F b ≠ 0) (ξ η : K) (hη : η ^ n = F.eval ξ)
    (hξ : (nrmK n F b).eval ξ ≠ 0) : ordK n F b (some (ξ, η)) = 0 := by
  classical
  have hn1 : 0 < n := Nat.pos_of_ne_zero fun h => hn (by rw [h, Nat.cast_zero])
  have hs := sum_fibre n hn F b hN ξ
  rw [rootMultiplicity_eq_zero hξ, Nat.cast_zero, WithTop.coe_zero] at hs
  have hmem : η ∈ (nthRoots n (F.eval ξ)).toFinset := Multiset.mem_toFinset.2 ((mem_nthRoots hn1).2 hη)
  exact le_antisymm ((Finset.single_le_sum (fun i _ => ordK_nonneg_aff n F b ξ i) hmem).trans hs.le)
    (ordK_nonneg_aff n F b ξ η)

section DS1

variable {n : ℕ} {f : PQ} {gw : GoodW} (hgood : goodRed5 p n f gw = true)
  (hgcd : Nat.gcd n f.natDegree = 1) (b : Fin n → Polynomial ℚ)
  (hb : ∀ k i, pInt p ((b k).coeff i) = true) (hb0 : ∃ k i, pUnit p ((b k).coeff i) = true)
include hgood hgcd hb hb0

/-- **D-S1 at a non-branch point `(ξ̄, η̄)`, `η̄ ≠ 0`.** -/
theorem specialization_nonbranch (ξb ηb : 𝓀[𝕂]) (hηb : ηb ≠ 0)
    (hPb : onCurveK n (redPoly (p := p) (CPolynomial.toPoly f)) (some (ξb, ηb))) :
    ordK n (redPoly (p := p) (CPolynomial.toPoly f)) (fun k => redPoly (p := p) (b k)) (some (ξb, ηb)) =
      ∑ᶠ (P : PtK 𝕂) (_ : onCurveK n (toKK (p := p) (CPolynomial.toPoly f)) P ∧
          redPt P = some (ξb, ηb)),
        ordK n (toKK (p := p) (CPolynomial.toPoly f)) (fun k => toKK (p := p) (b k)) P := by
  classical
  obtain ⟨hmod, hf, -, -, -, -⟩ := goodRed5_unpack hgood
  have hn1 : 0 < n := by have := two_le_of_mod n hmod; omega
  have hnK := natCast_ne_zero_K (p := p) n hmod
  have hnk := natCast_ne_zero_res (p := p) n hmod
  have hfi := qInt_toPoly (p := p) f hf
  have hbi : ∀ k, QInt p (b k) := fun k => qInt_of_pInt _ (hb k)
  obtain ⟨hN, hNb, hred, hNi⟩ := ds1_norms hgood hgcd b hb hb0
  set fP := CPolynomial.toPoly f
  set F := toKK (p := p) fP
  set Fb := redPoly (p := p) fP
  set N := nrmK n F (fun k => toKK (p := p) (b k))
  set Nb := nrmK n Fb (fun k => redPoly (p := p) (b k))
  have hFi : IntPoly F := intPoly_toKK _ hfi
  have hPb' : ηb ^ n = Fb.eval ξb := hPb
  by_cases hroot : Nb.eval ξb = 0
  swap
  · -- both sides vanish
    rw [ordK_eq_zero_of_not_root n hnk Fb _ hNb ξb ηb hPb' hroot]
    symm
    refine finsum_eq_zero_of_forall_eq_zero fun P => ?_
    rw [finsum_eq_if]
    split_ifs with hc
    · obtain ⟨hon, hrd⟩ := hc
      rcases P with _ | ⟨ξ, η⟩
      · simp [redPt] at hrd
      simp only [onCurveK] at hon
      simp only [redPt] at hrd
      split_ifs at hrd with hξ1
      simp only [Option.some.injEq, Prod.mk.injEq] at hrd
      by_contra hne
      have hNξ : N.eval ξ = 0 := by
        by_contra h; exact hne (ordK_eq_zero_of_not_root n hnK F _ hN ξ η hon h)
      apply hroot
      have hpos : 0 < (redP N).rootMultiplicity ξb := by
        rw [rootMultiplicity_redP N hNi (by rw [hred]; exact hNb), Multiset.card_pos_iff_exists_mem]
        exact ⟨ξ, Multiset.mem_filter.2 ⟨Multiset.mem_filter.2 ⟨(mem_roots hN).2 hNξ, hξ1⟩, hrd.1⟩⟩
      rw [hred] at hpos
      exact ((rootMultiplicity_pos hNb).1 hpos)
    · rfl
  -- `ξ̄` and `η̄` are algebraic; lift to a centre over some `𝒪_r`
  set fZ := zLift fP hfi
  set bZ : Fin n → ℤ_[p][X] := fun k => zLift (b k) (hbi k)
  set NZ := (mulMatG n fZ bZ).det
  have hNbZ : Nb = (NZ.map red).map zmodK := nrmK_redPoly_zLift n fP hfi b hbi
  have hFbZ : Fb = (fZ.map red).map zmodK := redPoly_zLift fP hfi
  have hNZr : NZ.map red ≠ 0 := fun h => hNb (by rw [hNbZ, h, Polynomial.map_zero])
  have hξ := integral_of_root hNZr (by rw [← hNbZ]; exact hroot)
  have hη := integral_nthRoot n hn1 hξ (fZ.map red) (by rw [← hFbZ]; exact hPb')
  obtain ⟨r, G, c, Y, hc, hY, hY0, hYr⟩ :=
    exists_centre_n n hnk fZ hξ hη hηb (by rw [← hFbZ]; exact hPb')
  obtain ⟨ζZ, hζZ, hζr⟩ := exists_primitiveRoot_padic' n hn1 hmod
  have hS := G.intSub
  have hzp_inj : Function.Injective G.zp := fun x y h => by
    have := congrArg (fun z : G.R => (z : 𝕂)) h
    simp only [Gen.coe_zp] at this
    rw [IsScalarTower.algebraMap_eq ℤ_[p] ℚ_[p] 𝕂] at this
    exact FaithfulSMul.algebraMap_injective ℤ_[p] ℚ_[p] ((algebraMap ℚ_[p] 𝕂).injective this)
  have hrdS : (rdS hS).comp G.zp = zmodK.comp red := RingHom.ext fun z => by
    simp only [RingHom.comp_apply, rdS_apply, Gen.coe_zp, rd_psi]
  have hsub : ∀ Q : ℤ_[p][X], (Q.map G.zp).map G.R.subtype = Q.map ψ := fun Q => by
    rw [Polynomial.map_map]; rfl
  have hrd : ∀ Q : ℤ_[p][X], (Q.map G.zp).map (rdS hS) = (Q.map red).map zmodK := fun Q => by
    rw [Polynomial.map_map, hrdS, ← Polynomial.map_map]
  have hζ : IsPrimitiveRoot (G.zp ζZ) n := hζZ.map_of_injective hzp_inj
  have hζk : IsPrimitiveRoot (rdS hS (G.zp ζZ)) n := by
    rw [← RingHom.comp_apply, hrdS, RingHom.comp_apply]; exact hζr
  have hFS : (fZ.map G.zp).map G.R.subtype = F := by rw [hsub, zLift_psi]
  have hBS : ∀ k, ((bZ k).map G.zp).map G.R.subtype = toKK (p := p) (b k) := fun k => by
    rw [hsub, zLift_psi]
  have hFSr : (fZ.map G.zp).map (rdS hS) = Fb := by rw [hrd, hFbZ]
  have hBSr : ∀ k, ((bZ k).map G.zp).map (rdS hS) = redPoly (p := p) (b k) := fun k => by
    rw [hrd, redPoly_zLift]
  have hNb' : nrmK n ((fZ.map G.zp).map (rdS hS)) (fun k => ((bZ k).map G.zp).map (rdS hS)) ≠ 0 := by
    simp only [hFSr, hBSr]; exact hNb
  have key := spec_disc hS n hnK hnk (fZ.map G.zp) (fun k => (bZ k).map G.zp) c Y hY hY0
    (G.zp ζZ) hζ hζk hNb'
  have hcξ : rdS hS c = ξb := hc
  have hYη : rdS hS (PowerSeries.constantCoeff Y) = ηb := hYr
  simp only [hFS, hBS, hFSr, hBSr, hcξ, hYη] at key
  exact key

/-- **D-S1 (C2, specialization)** at every point of `C̄`, from the three cases. -/
theorem specialization_cases (Pb : PtK 𝓀[𝕂])
    (hPb : onCurveK n (redPoly (p := p) (CPolynomial.toPoly f)) Pb) :
    ordK n (redPoly (p := p) (CPolynomial.toPoly f)) (fun k => redPoly (p := p) (b k)) Pb =
      ∑ᶠ (P : PtK 𝕂) (_ : onCurveK n (toKK (p := p) (CPolynomial.toPoly f)) P ∧ redPt P = Pb),
        ordK n (toKK (p := p) (CPolynomial.toPoly f)) (fun k => toKK (p := p) (b k)) P := by
  rcases Pb with _ | ⟨ξb, ηb⟩
  · exact specialization_inf hgood hgcd b hb hb0
  · by_cases hη : ηb = 0
    · subst hη; exact specialization_branch hgood hgcd b hb hb0 ξb hPb
    · exact specialization_nonbranch hgood hgcd b hb hb0 ξb ηb hη hPb

end DS1

/-- **D-S1 (C2, specialization).** At a good prime (`goodRed5`, `gcd(n, deg f) = 1`), for a
`p`-integral, primitive `Σ bₖ yᵏ`, the order of its reduction at a point `Pb` of `C̄` is the sum of
its orders at the points of `C` over `ℚ̄_p` reducing to `Pb`. -/
theorem specialization (C : Curve) [Fact (Irreducible C.toPolyK)] (f : PQ) (hf : superF C = some f)
    (gw : GoodW) (hp : goodRed5 p C.n f gw = true) (hgcd : Nat.gcd C.n f.natDegree = 1)
    (b : Fin C.n → Polynomial ℚ) (hb : ∀ k i, pInt p ((b k).coeff i) = true)
    (hb0 : ∃ k i, pUnit p ((b k).coeff i) = true)
    (Pb : PtK 𝓀[𝕂]) (hPb : onCurveK C.n (redPoly (p := p) (CompPoly.CPolynomial.toPoly f)) Pb) :
    ordK C.n (redPoly (p := p) (CompPoly.CPolynomial.toPoly f)) (fun k => redPoly (p := p) (b k)) Pb =
      ∑ᶠ (P : PtK 𝕂) (_ : onCurveK C.n (toKK (p := p) (CompPoly.CPolynomial.toPoly f)) P ∧ redPt P = Pb),
        ordK C.n (toKK (p := p) (CompPoly.CPolynomial.toPoly f)) (fun k => toKK (p := p) (b k)) P :=
  specialization_cases hp hgcd b hb hb0 Pb hPb

end Risch.G5
