import Risch.AlgC.M3.DS1Aff3
import Risch.AlgC.M3.Spec3
import Risch.G5.Base.RedBridge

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

/-- **The auxiliary norm of `c` is nonzero.** If it vanished, at an auxiliary point over `ξ⁻¹` (`ξ ≠ 0`,
`F(ξ) ≠ 0`) one conjugate series would vanish, so the auxiliary order there would be `⊤`; by identity (2) it is
a sum of orders of `z` at affine points, finite since `nrmK n F b ≠ 0`. -/
theorem aux_nrm_ne_zero [IsAlgClosed L] (n : ℕ) (hn : (n : L) ≠ 0) (F : L[X])
    (hd1 : 1 ≤ F.natDegree) (b : Fin n → L[X]) (hN : Risch.G5.nrmK n F b ≠ 0) (M : ℕ)
    (hM : ∀ m : Fin (Nat.gcd n F.natDegree),
      ((pnRem n (n / Nat.gcd n F.natDegree) (Nat.gcd n F.natDegree) F b).coeff m).natDegree +
        F.natDegree / Nat.gcd n F.natDegree * m ≤ M) :
    Risch.G5.nrmK (Nat.gcd n F.natDegree) F.reverse
      (pnC n (n / Nat.gcd n F.natDegree) (Nat.gcd n F.natDegree) (F.natDegree / Nat.gcd n F.natDegree) M F b) ≠ 0 := by
  classical
  set g := Nat.gcd n F.natDegree with hgdef
  set e := n / g with hedef
  set β := F.natDegree / g with hβdef
  set c := pnC n e g β M F b with hc
  have hF0 : F ≠ 0 := fun h => by rw [h, natDegree_zero] at hd1; omega
  have hn0 : n ≠ 0 := fun h => hn (by rw [h, Nat.cast_zero])
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero hn0)
  have heg : e * g = n := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have hβg : β * g = F.natDegree := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  have he0 : 0 < e := Nat.pos_of_ne_zero fun h => by rw [h, zero_mul] at heg; exact hn0 heg.symm
  have hgL : (g : L) ≠ 0 := by intro h0; apply hn; rw [← heg, Nat.cast_mul, h0, mul_zero]
  have heL : (e : L) ≠ 0 := by intro h0; apply hn; rw [← heg, Nat.cast_mul, h0, zero_mul]
  haveI : NeZero (g : L) := ⟨hgL⟩
  haveI : NeZero (e : L) := ⟨heL⟩
  obtain ⟨ζg, hζg⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot L g
  obtain ⟨ζe, hζe⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot L e
  -- a point `ξ ≠ 0` with `F(ξ) ≠ 0`
  obtain ⟨ξ, hξ⟩ : ∃ ξ : L, ξ ∉ (X * F).roots.toFinset := Infinite.exists_notMem_finset _
  have hXF : X * F ≠ 0 := mul_ne_zero X_ne_zero hF0
  rw [Multiset.mem_toFinset, mem_roots hXF, IsRoot, eval_mul, eval_X] at hξ
  have hξ0 : ξ ≠ 0 := fun h => hξ (by rw [h, zero_mul])
  have hFξ : F.eval ξ ≠ 0 := fun h => hξ (by rw [h, mul_zero])
  obtain ⟨η, hη⟩ := IsAlgClosed.exists_pow_nat_eq (F.eval ξ) (Nat.pos_of_ne_zero hn0)
  have hη0 : η ≠ 0 := by rintro rfl; rw [zero_pow hn0] at hη; exact hFξ hη.symm
  set w₀ := η ^ e * ξ⁻¹ ^ β with hw₀
  have hw₀0 : w₀ ≠ 0 := mul_ne_zero (pow_ne_zero _ hη0) (pow_ne_zero _ (inv_ne_zero hξ0))
  letI : Invertible ξ := invertibleOfNonzero hξ0
  have hrev : F.reverse.eval ξ⁻¹ * ξ ^ F.natDegree = F.eval ξ := by
    have := Polynomial.eval₂_reverse_mul_pow (RingHom.id L) ξ F
    simpa [invOf_eq_inv] using this
  have hw₀g : w₀ ^ g = F.reverse.eval ξ⁻¹ := by
    rw [hw₀, mul_pow, ← pow_mul, heg, ← pow_mul, hβg, hη, ← hrev, inv_pow, mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero _ hξ0), mul_one]
  obtain ⟨hW, hW0⟩ := Risch.G5.brK_spec' g hgL F.reverse ξ⁻¹ w₀ hw₀0 hw₀g
  set W := Risch.G5.brK g F.reverse ξ⁻¹ w₀ with hWdef
  intro h0
  have hprod := Risch.G5.shiftK_nrmK g F.reverse c ξ⁻¹ ζg hζg W hW (by rw [hW0]; exact hw₀0)
  rw [h0] at hprod
  have hz : Risch.G5.shiftK (0 : L[X]) ξ⁻¹ = 0 := by simp [Risch.G5.shiftK]
  rw [hz] at hprod
  obtain ⟨j, -, hj⟩ := Finset.prod_eq_zero_iff.1 hprod.symm
  -- the auxiliary point `(ξ⁻¹, ζgʲ w₀)` has order `⊤`
  set w' := ζg ^ (j : ℕ) * w₀ with hw'
  have hw'0 : w' ≠ 0 := mul_ne_zero (pow_ne_zero _ (hζg.ne_zero hg.ne')) hw₀0
  have hbr' : Risch.G5.brK g F.reverse ξ⁻¹ w' = PowerSeries.C (ζg ^ (j : ℕ)) * W := by
    refine Risch.G5.brK_eq g hgL F.reverse ξ⁻¹ w' hw'0 _ ?_ ?_
    · rw [mul_pow, hW, ← map_pow, ← pow_mul, mul_comm (j : ℕ) g, pow_mul, hζg.pow_eq_one, one_pow, map_one,
        one_mul]
    · rw [map_mul, PowerSeries.constantCoeff_C, hW0]
  have htop : Risch.G5.ordK g F.reverse c (some (ξ⁻¹, w')) = ⊤ := by
    rw [Risch.G5.ordK, if_pos hw'0, hbr', map_pow, hj]
    simp [Risch.G5.ofENat]
    rfl
  -- identity (2) at a point over it
  obtain ⟨η', hη'⟩ := IsAlgClosed.exists_pow_nat_eq (w' * ξ ^ β) he0
  have hη'0 : η' ≠ 0 := by
    rintro rfl; rw [zero_pow he0.ne'] at hη'
    exact mul_ne_zero hw'0 (pow_ne_zero _ hξ0) hη'.symm
  have hwη : η' ^ e * ξ⁻¹ ^ β = w' := by
    rw [hη', mul_assoc, ← mul_pow, mul_inv_cancel₀ hξ0, one_pow, mul_one]
  have hP' : η' ^ n = F.eval ξ := by
    rw [← heg, pow_mul, hη', mul_pow, hw', mul_pow, ← pow_mul, mul_comm (j : ℕ) g, pow_mul,
      hζg.pow_eq_one, one_pow, one_mul, hw₀g, ← pow_mul, hβg, hrev]
  have hid := ordK_aux_affine n hn F hF0 b M hM ξ η' hξ0 hη'0 hP' ζe hζe
  rw [hwη, htop] at hid
  have hfin : ∀ i : Fin e, Risch.G5.ordK n F b (some (ξ, ζe ^ (i : ℕ) * η')) ≠ ⊤ := fun i =>
    Risch.G5.ordK_ne_top_aff n hn F b hN ξ _ (by
      rw [mul_pow, hP', ← pow_mul, show (i : ℕ) * n = e * ((i : ℕ) * g) by rw [← heg]; ring, pow_mul,
        hζe.pow_eq_one, one_pow, one_mul])
  exact (WithTop.sum_ne_top.2 fun i _ => hfin i) hid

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
  have hNbaux := aux_nrm_ne_zero n hnk Fb (by rw [hFbd]; exact hd1) _ hNb M hMk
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
