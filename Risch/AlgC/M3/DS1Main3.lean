import Risch.AlgC.M3.DS1Aff3
import Risch.AlgC.M3.Spec3

/-!
# ADR 0060 stage S4: D-S1 at the points at infinity, assembled (`ds1inf_plan.md`)

At `.inr ū` on the reduced curve: `ord(z̄) = Σ ord(z)` over the `𝕂`-points reducing to `.inr ū`. Both sides go to
the auxiliary curve `wᵍ = rev f(T)`: the left by identity (1) over `𝓀`, the right by identities (1) and (2) over
`𝕂` (`regroup_inf`), and milestone 2's `spec_disc` there at `(0, ū)`.
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M3

open Polynomial Risch.JacK Valued

section Lemmas

lemma reverse_map_of_natDegree {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B) (P : A[X])
    (h : (P.map φ).natDegree = P.natDegree) : (P.map φ).reverse = P.reverse.map φ := by
  rw [Polynomial.reverse, Polynomial.reverse, h, reflect_map]


variable {L : Type} [Field L]

/-- The auxiliary norm of `c` is nonzero (sorry'd while the assembly is checked). -/
theorem aux_nrm_ne_zero [IsAlgClosed L] (n : ℕ) (hn : (n : L) ≠ 0) (F : L[X]) (hsep : F.Separable)
    (hd1 : 1 ≤ F.natDegree) (b : Fin n → L[X]) (hN : Risch.G5.nrmK n F b ≠ 0) (M : ℕ)
    (hM : ∀ m : Fin (Nat.gcd n F.natDegree),
      ((pnRem n (n / Nat.gcd n F.natDegree) (Nat.gcd n F.natDegree) F b).coeff m).natDegree +
        F.natDegree / Nat.gcd n F.natDegree * m ≤ M) :
    Risch.G5.nrmK (Nat.gcd n F.natDegree) F.reverse
      (pnC n (n / Nat.gcd n F.natDegree) (Nat.gcd n F.natDegree) (F.natDegree / Nat.gcd n F.natDegree) M F b) ≠ 0 :=
  sorry

variable {p : ℕ} [Fact p.Prime]

local notation "𝕂" => PadicAlgCl p

/-- **The regrouping over `𝕂`** (sorry'd while the assembly is checked). -/
theorem regroup_inf (n : ℕ) (F : 𝕂[X]) (hFi : IntPoly F)
    (hlc : ‖F.leadingCoeff‖ = 1) (hn : (n : 𝕂) ≠ 0)
    (hgk : ((Nat.gcd n F.natDegree : ℕ) : 𝓀[𝕂]) ≠ 0) (b : Fin n → 𝕂[X]) (hN : Risch.G5.nrmK n F b ≠ 0) (M : ℕ)
    (hM : ∀ m : Fin (Nat.gcd n F.natDegree),
      ((pnRem n (n / Nat.gcd n F.natDegree) (Nat.gcd n F.natDegree) F b).coeff m).natDegree +
        F.natDegree / Nat.gcd n F.natDegree * m ≤ M)
    (ub : 𝓀[𝕂]) (hub : ub ^ Nat.gcd n F.natDegree = rd F.leadingCoeff) :
    ∑ᶠ (Q : Risch.G5.PtK 𝕂) (_ : Risch.G5.onCurveK (Nat.gcd n F.natDegree) F.reverse Q ∧
        Risch.G5.redPt Q = some (0, ub)),
      Risch.G5.ordK (Nat.gcd n F.natDegree) F.reverse
        (pnC n (n / Nat.gcd n F.natDegree) (Nat.gcd n F.natDegree) (F.natDegree / Nat.gcd n F.natDegree) M F b) Q =
      ((M : ℤ) : WithTop ℤ) + ∑ᶠ (P : PtK3 𝕂) (_ : onCurveK3 n F P ∧ redPt3 n F.natDegree P = .inr ub),
        ordK3 n F b P :=
  sorry

end Lemmas

end Risch.AlgC.M3

namespace Risch.G5.K

open Polynomial Valued Risch.GC Risch.GC.K CompPoly Risch.JacK Risch.JacK.Unram Risch.AlgC.M3

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

section DS1Inf

variable (R : DegOnePrime K) [hp : Fact R.p.Prime] {σ₀ : K →+* ℚ_[R.p]} (hR : R.Realizes σ₀)

local notation "𝕂" => PadicAlgCl R.p
local notation "ψ" => algebraMap ℤ_[R.p] (PadicAlgCl R.p)
local notation "red" => (PadicInt.toZMod : ℤ_[R.p] →+* ZMod R.p)

variable {n : ℕ} {f : Poly K} {gw : GoodWK K} (hgood : goodRed5K R n f gw = true)
  (hd1 : 1 ≤ f.natDegree) (b : Fin n → Polynomial K)
  (hb : ∀ k i, pIntK R ((b k).coeff i) = true) (hb0 : ∃ k i, pUnitK R ((b k).coeff i) = true)
include hR hgood hd1 hb hb0

/-- **D-S1 at a point at infinity `.inr ū` of `C̄`** (K1). -/
theorem specialization_inf3 (ub : 𝓀[𝕂])
    (hPb : onCurveK3 n (redPolyσ σ₀ (CPolynomial.toPoly f)) (.inr ub)) :
    ordK3 n (redPolyσ σ₀ (CPolynomial.toPoly f)) (fun k => redPolyσ σ₀ (b k)) (.inr ub) =
      ∑ᶠ (P : PtK3 𝕂) (_ : onCurveK3 n (toKKσ (embσ σ₀) (CPolynomial.toPoly f)) P ∧
          redPt3 n f.natDegree P = .inr ub),
        ordK3 n (toKKσ (embσ σ₀) (CPolynomial.toPoly f)) (fun k => toKKσ (embσ σ₀) (b k)) P := by
  classical
  obtain ⟨hmod, hf, -, -, hlc, -⟩ := goodRed5_unpackK R hgood
  have hn2 := G5.two_le_of_mod n hmod
  have hnK := G5.natCast_ne_zero_K (p := R.p) n hmod
  have hnk := G5.natCast_ne_zero_res (p := R.p) n hmod
  have hfi := qInt_toPolyσ R hR f hf
  have hbi : ∀ k, QIntσ σ₀ (b k) := fun k => qInt_of_pIntσ R hR _ (hb k)
  obtain ⟨hN, hNb, -, -⟩ := ds1_normsσ_d1 R hR hgood hd1 b hb hb0
  set fP := CPolynomial.toPoly f with hfP
  set F := toKKσ (embσ σ₀) fP with hFdef
  set Fb := redPolyσ σ₀ fP with hFbdef
  set fZ := zLiftσ σ₀ fP hfi with hfZ
  set bZ : Fin n → ℤ_[R.p][X] := fun k => zLiftσ σ₀ (b k) (hbi k) with hbZ
  set φr : ℤ_[R.p] →+* 𝓀[𝕂] := zmodK.comp red with hφr
  have hFZ : F = fZ.map ψ := (zLift_psiσ σ₀ fP hfi).symm
  have hBZ : (fun k => toKKσ (embσ σ₀) (b k)) = fun k => (bZ k).map ψ :=
    funext fun k => (zLift_psiσ σ₀ (b k) (hbi k)).symm
  have hFbZ : Fb = fZ.map φr := by rw [hFbdef, redPoly_zLiftσ σ₀ fP hfi, Polynomial.map_map]
  have hBbZ : (fun k => redPolyσ σ₀ (b k)) = fun k => (bZ k).map φr :=
    funext fun k => by rw [redPoly_zLiftσ σ₀ (b k) (hbi k), Polynomial.map_map]
  -- degrees
  have hlc' : pUnitK R (fP.coeff fP.natDegree) = true := by
    rw [hfP, ← CPolynomial.natDegree_toPoly, ← CPolynomial.coeff_toPoly]; exact hlc
  have hFbd : Fb.natDegree = f.natDegree := by
    rw [hFbdef, natDegree_redPoly_eqσ R hR _ hlc', hfP, CPolynomial.natDegree_toPoly]
  have hψinj : Function.Injective ψ := by
    intro x y h
    rw [IsScalarTower.algebraMap_eq ℤ_[R.p] ℚ_[R.p] (PadicAlgCl R.p), RingHom.comp_apply,
      RingHom.comp_apply] at h
    exact FaithfulSMul.algebraMap_injective ℤ_[R.p] ℚ_[R.p] ((algebraMap ℚ_[R.p] _).injective h)
  have hFd : F.natDegree = f.natDegree := by
    rw [hFdef, toKKσ, natDegree_map_eq_of_injective (embσ σ₀).injective, hfP, CPolynomial.natDegree_toPoly]
  have hfZd : fZ.natDegree = f.natDegree := by
    rw [← hFd, hFZ, natDegree_map_eq_of_injective hψinj]
  set d := f.natDegree with hd
  set g := Nat.gcd n d with hgdef
  set e := n / g with hedef
  set β := d / g with hβdef
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ (by omega)
  -- the shift `M`, from the `ℤ_p`-level data
  set M : ℕ := Finset.univ.sup fun m : Fin g => ((pnRem n e g fZ bZ).coeff m).natDegree + β * m with hMdef
  have hMZ : ∀ m : Fin g, ((pnRem n e g fZ bZ).coeff m).natDegree + β * m ≤ M := fun m =>
    Finset.le_sup (f := fun m : Fin g => ((pnRem n e g fZ bZ).coeff m).natDegree + β * m) (Finset.mem_univ m)
  have hMφ : ∀ {B : Type} [CommRing B] (φ : ℤ_[R.p] →+* B) (m : Fin g),
      ((pnRem n e g (fZ.map φ) (fun k => (bZ k).map φ)).coeff m).natDegree + β * m ≤ M := by
    intro B _ φ m
    rw [pnRem_map φ n e g hg, Polynomial.coeff_map, Polynomial.coe_mapRingHom]
    exact le_trans (Nat.add_le_add_right (natDegree_map_le) _) (hMZ m)
  -- the left side, over `𝓀`
  have hFb0 : Fb ≠ 0 := fun h => by rw [h, natDegree_zero] at hFbd; omega
  have hMk : ∀ m : Fin (Nat.gcd n Fb.natDegree),
      ((pnRem n (n / Nat.gcd n Fb.natDegree) (Nat.gcd n Fb.natDegree) Fb (fun k => redPolyσ σ₀ (b k))).coeff m).natDegree +
        Fb.natDegree / Nat.gcd n Fb.natDegree * m ≤ M := by
    rw [hFbd, hFbZ, hBbZ]; exact hMφ φr
  have hL := ordK3_inr_add_M n hnk Fb hFb0 (fun k => redPolyσ σ₀ (b k)) M hMk ub hPb
  rw [hFbd] at hL
  -- the point `(0, ū)` of the reduced auxiliary curve
  have hPb' : ub ^ g = Fb.leadingCoeff := by
    have h := hPb
    change (X ^ Nat.gcd n Fb.natDegree - Polynomial.C Fb.leadingCoeff).IsRoot ub at h
    rw [IsRoot, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero, hFbd] at h
    exact h
  have hub0 : ub ≠ 0 := by
    rintro rfl; rw [zero_pow hg.ne'] at hPb'; exact leadingCoeff_ne_zero.2 hFb0 hPb'.symm
  set VZ := fZ.reverse with hVZ
  have hfZb : (fZ.map φr).natDegree = fZ.natDegree := by rw [← hFbZ, hFbd, hfZd]
  have hfZk : (fZ.map ψ).natDegree = fZ.natDegree := natDegree_map_eq_of_injective hψinj _
  have hVb : Fb.reverse = VZ.map φr := by rw [hFbZ, reverse_map_of_natDegree φr fZ hfZb]
  have hVk : F.reverse = VZ.map ψ := by rw [hFZ, reverse_map_of_natDegree ψ fZ hfZk]
  have hpt : ub ^ g = ((VZ.map red).map zmodK).eval 0 := by
    rw [Polynomial.map_map, ← hφr, ← hVb, ← coeff_zero_eq_eval_zero, coeff_zero_reverse, hPb']
  have hξ : ∃ q : (ZMod R.p)[X], q.Monic ∧ (q.map zmodK).eval (0 : 𝓀[𝕂]) = 0 :=
    ⟨X, monic_X, by simp⟩
  have hη := G5.integral_nthRoot g hg hξ (VZ.map red) hpt
  have hgn : g ∣ n := Nat.gcd_dvd_left _ _
  have hgk : (g : 𝓀[𝕂]) ≠ 0 := by
    obtain ⟨k, hk⟩ := hgn; intro h0; apply hnk; rw [hk, Nat.cast_mul, h0, zero_mul]
  have hgK : (g : 𝕂) ≠ 0 := Nat.cast_ne_zero.2 hg.ne'
  obtain ⟨r, G, c0, Y, hc0, hY, hY0, hYr⟩ := G5.exists_centre_n g hgk VZ hξ hη hub0 hpt
  obtain ⟨ζZ, hζZ, hζr⟩ : ∃ ζ : ℤ_[R.p], IsPrimitiveRoot ζ g ∧ IsPrimitiveRoot (zmodK (red ζ)) g := by
    by_cases hg1 : g = 1
    · rw [hg1]; exact ⟨1, IsPrimitiveRoot.one, by rw [map_one, map_one]; exact IsPrimitiveRoot.one⟩
    · refine G5.exists_primitiveRoot_padic' g hg ?_
      rw [← Nat.mod_mod_of_dvd R.p hgn, hmod]
      exact Nat.mod_eq_of_lt (by omega)
  have hS := G.intSub
  have hzp_inj : Function.Injective G.zp := fun x y h => by
    have := congrArg (fun z : G.R => (z : 𝕂)) h
    simp only [Gen.coe_zp] at this
    exact hψinj this
  have hrdS : (rdS hS).comp G.zp = φr := RingHom.ext fun z => by
    simp only [RingHom.comp_apply, rdS_apply, Gen.coe_zp, rd_psi, hφr]
  have hsub : ∀ Q : ℤ_[R.p][X], (Q.map G.zp).map G.R.subtype = Q.map ψ := fun Q => by
    rw [Polynomial.map_map]; rfl
  have hrd : ∀ Q : ℤ_[R.p][X], (Q.map G.zp).map (rdS hS) = Q.map φr := fun Q => by
    rw [Polynomial.map_map, hrdS]
  have hζ : IsPrimitiveRoot (G.zp ζZ) g := hζZ.map_of_injective hzp_inj
  have hζk : IsPrimitiveRoot (rdS hS (G.zp ζZ)) g := by
    rw [← RingHom.comp_apply, hrdS]; exact hζr
  -- `c` over `ℤ_p`, `𝕂` and `𝓀`
  set cZ : Fin g → ℤ_[R.p][X] := pnC n e g β M fZ bZ with hcZ
  have hcK : pnC n e g β M F (fun k => toKKσ (embσ σ₀) (b k)) = fun m => (cZ m).map ψ := by
    rw [hFZ, hBZ]; funext m; exact pnC_map ψ n e g β M hg fZ bZ m
  have hck : pnC n e g β M Fb (fun k => redPolyσ σ₀ (b k)) = fun m => (cZ m).map φr := by
    rw [hFbZ, hBbZ]; funext m; exact pnC_map φr n e g β M hg fZ bZ m
  -- `F̄` is separable (the Bézout pair reduces)
  have hsepb : Fb.Separable := by
    obtain ⟨-, -, hs, ht, -, hbz⟩ := goodRed5_unpackK R hgood
    have hsi := qInt_toPolyσ R hR gw.s hs
    have hti := qInt_toPolyσ R hR gw.t ht
    have hB := congrArg (redPolyσ σ₀) (bezout_toPolyK hbz)
    rw [redPoly_addσ (qInt_mulσ hsi hfi) (qInt_mulσ hti (qInt_derivativeσ hfi)), redPoly_mulσ hsi hfi,
      redPoly_mulσ hti (qInt_derivativeσ hfi), redPoly_derivativeσ hfi, redPoly_oneσ] at hB
    exact ⟨_, _, hB⟩
  have hNbaux := aux_nrm_ne_zero n hnk Fb hsepb (by rw [hFbd]; exact hd1) _ hNb M hMk
  rw [hFbd, hck, hVb] at hNbaux
  have hNb' : G5.nrmK g ((VZ.map G.zp).map (rdS hS)) (fun m => ((cZ m).map G.zp).map (rdS hS)) ≠ 0 := by
    simp only [hrd]; exact hNbaux
  have key := G5.spec_disc hS g hgK hgk (VZ.map G.zp) (fun m => (cZ m).map G.zp) c0 Y hY hY0 (G.zp ζZ) hζ hζk hNb'
  have hc0' : rdS hS c0 = 0 := hc0
  have hY0' : rdS hS (PowerSeries.constantCoeff Y) = ub := hYr
  simp only [hrd, hsub, hc0', hY0'] at key
  rw [← hVb, ← hVk] at key
  rw [show (fun m => (cZ m).map φr) = pnC n e g β M Fb (fun k => redPolyσ σ₀ (b k)) from hck.symm,
    show (fun m => (cZ m).map ψ) = pnC n e g β M F (fun k => toKKσ (embσ σ₀) (b k)) from hcK.symm] at key
  -- the regrouping over `𝕂`
  have hFi : IntPoly F := intPoly_toKKσ σ₀ fP hfi
  have hlcF : ‖F.leadingCoeff‖ = 1 := by
    rw [hFdef, toKKσ, leadingCoeff_map_of_injective (embσ σ₀).injective, Polynomial.leadingCoeff]
    exact norm_eq_one_of_pUnitσ R hR _ hlc'
  have hub' : ub ^ Nat.gcd n F.natDegree = rd F.leadingCoeff := by
    rw [hFd, hPb', Polynomial.leadingCoeff, Polynomial.leadingCoeff, hFbd, hFd, hFbdef, redPolyσ, coeff_redP]
  have hMK : ∀ m : Fin (Nat.gcd n F.natDegree),
      ((pnRem n (n / Nat.gcd n F.natDegree) (Nat.gcd n F.natDegree) F
        (fun k => toKKσ (embσ σ₀) (b k))).coeff m).natDegree + F.natDegree / Nat.gcd n F.natDegree * m ≤ M := by
    rw [hFd, hFZ, hBZ]; exact hMφ ψ
  have hgk' : ((Nat.gcd n F.natDegree : ℕ) : 𝓀[𝕂]) ≠ 0 := by rw [hFd]; exact hgk
  have hreg := regroup_inf n F hFi hlcF hnK hgk' _ hN M hMK ub hub'
  rw [hFd] at hreg
  rw [← key, ← hL] at hreg
  rw [add_comm (ordK3 _ _ _ _)] at hreg
  exact WithTop.add_left_cancel WithTop.coe_ne_top hreg

end DS1Inf

end Risch.G5.K
