import Risch.JacK.CentreOuts
import Risch.JacK.O2Contrib
import Risch.JacK.O2T6
import Risch.JacK.Phase1C

/-!
# ADR 0027 K5 (T8): a conjugate pair centre's outputs

`conjOut`: the conjugate pair's `CentreOut` (two discs, branches `Y = s·Y₀` and `−Y` over `𝒪₂`; residues
through `conj_contrib`, `λ` through `lam_conj_pair`, T6 data `ℓ = L₀`, `Δ = 2B`, columns in `colF` form
with `u = Y₀⁻¹`, Step 8 through `B = 0 ⇒ σW = W`). Helpers: `tr_map_poly`, `conj_Y_facts`,
`conj_G_form`, `conj_inputs`.
-/

open Polynomial

namespace Risch.JacK.O2

variable {p : ℕ} [hp : Fact p.Prime] {Q : QP2 p}

local notation "𝕂" => PadicAlgCl p
local notation "ψ" => algebraMap ℤ_[p] (PadicAlgCl p)

open Risch.Jac.Padic (sh toQ)
open Risch.JacK.Cp (jq jz OCp ι)

lemma tr_map_poly {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (a b f : R[X]) (j : ℕ) :
    ((Risch.Jac.Padic.tr a b f j).1.map φ, (Risch.Jac.Padic.tr a b f j).2.map φ) =
      Risch.Jac.Padic.tr (a.map φ) (b.map φ) (f.map φ) j := by
  induction j with
  | zero => simp [Risch.Jac.Padic.tr]
  | succ j ih =>
    simp only [Risch.Jac.Padic.tr, Polynomial.map_add, Polynomial.map_mul]
    rw [← ih]

/-- The branch over `𝒪₂` and its inverse. -/
lemma conj_Y_facts {f : ℤ_[p][X]} {c : ℤ_[p]} {Y₀ Y₀inv : PowerSeries ℤ_[p]} {sinv : Q.R}
    (hY : sh c f = PowerSeries.C Q.a * Y₀ ^ 2) (hY₀ : Y₀ * Y₀inv = 1) (hs : Q.sR * sinv = 1) :
    (PowerSeries.map Q.e₂ Y₀ * PowerSeries.C Q.sR) ^ 2 = sh (Q.e₂ c) (f.map Q.e₂) ∧
    (PowerSeries.map Q.e₂ Y₀ * PowerSeries.C Q.sR) * (PowerSeries.map Q.e₂ Y₀inv * PowerSeries.C sinv) = 1 := by
  constructor
  · rw [sh_map_e₂, hY, mul_pow, ← map_pow (PowerSeries.C) Q.sR, sR_sq, map_mul, PowerSeries.map_C,
      map_pow]
    ring
  · rw [show PowerSeries.map Q.e₂ Y₀ * PowerSeries.C Q.sR * (PowerSeries.map Q.e₂ Y₀inv * PowerSeries.C sinv) =
      PowerSeries.map Q.e₂ (Y₀ * Y₀inv) * PowerSeries.C (Q.sR * sinv) by rw [map_mul, map_mul]; ring,
      hY₀, hs, map_one, map_one, one_mul]

lemma conj_G_form {A B : ℤ_[p][X]} {c : ℤ_[p]} {Y₀ : PowerSeries ℤ_[p]} (ε : Q.R) :
    sh (Q.e₂ c) (A.map Q.e₂) + PowerSeries.C ε * sh (Q.e₂ c) (B.map Q.e₂) *
      (PowerSeries.map Q.e₂ Y₀ * PowerSeries.C Q.sR) =
    PowerSeries.map Q.e₂ (sh c A) + PowerSeries.C ε * PowerSeries.map Q.e₂ (sh c B * Y₀) * PowerSeries.C Q.sR := by
  rw [sh_map_e₂, sh_map_e₂, map_mul]; ring

lemma map_e₂_X_sub_C_pow (c : ℤ_[p]) (e : ℕ) :
    ((X - C c) ^ e : ℤ_[p][X]).map Q.e₂ = (X - C (Q.e₂ c)) ^ e := by
  rw [Polynomial.map_pow, Polynomial.map_sub, map_X, map_C]

lemma sh_X_sub_C_pow {R : Type*} [CommRing R] (c : R) (e : ℕ) :
    sh c ((X - C c) ^ e) = ((X ^ e : R[X]) : PowerSeries R) := by
  rw [sh, pow_comp, sub_comp, X_comp, C_comp]; simp


lemma isDistinguishedAt_pow_O2 {W : Polynomial Q.R}
    (hW : W.IsDistinguishedAt (IsLocalRing.maximalIdeal Q.R)) (N : ℕ) :
    (W ^ N).IsDistinguishedAt (IsLocalRing.maximalIdeal Q.R) := by
  induction N with
  | zero => rw [pow_zero]; exact ⟨⟨fun h => by simp [natDegree_one] at h⟩, monic_one⟩
  | succ n ih => rw [pow_succ]; exact ih.mul hW

/-- The `𝒪₂`-level inputs of `conj_contrib`, from the `ℤ_p` data. -/
lemma conj_inputs {A B A₁ B₁ Den Wo : ℤ_[p][X]} {c a : ℤ_[p]} {N : ℕ}
    {Y₀ Woinv : PowerSeries ℤ_[p]} {W : Polynomial Q.R} {h h' : PowerSeries Q.R} {e : ℕ}
    (hA : A = C a * Den + C (p : ℤ_[p]) * A₁) (hB : B = C (p : ℤ_[p]) * B₁)
    (hDen : Den = (X - C c) ^ e * Wo) (hWo : sh c Wo * Woinv = 1)
    (hG : PowerSeries.map Q.e₂ (sh c A) + PowerSeries.map Q.e₂ (sh c B * Y₀) * PowerSeries.C Q.sR =
        ((W ^ N : Polynomial Q.R) : PowerSeries Q.R) * h)
    (hGm : PowerSeries.map Q.e₂ (sh c A) - PowerSeries.map Q.e₂ (sh c B * Y₀) * PowerSeries.C Q.sR =
        (((W.map Q.sig) ^ N : Polynomial Q.R) : PowerSeries Q.R) * h') :
    A.map Q.e₂ = C (Q.e₂ a) * Den.map Q.e₂ + C (p : Q.R) * A₁.map Q.e₂ ∧
    B.map Q.e₂ = C (p : Q.R) * B₁.map Q.e₂ ∧
    sh (Q.e₂ c) (Den.map Q.e₂) = ((X ^ e : Polynomial Q.R) : PowerSeries Q.R) * sh (Q.e₂ c) (Wo.map Q.e₂) ∧
    sh (Q.e₂ c) (Wo.map Q.e₂) * PowerSeries.map Q.e₂ Woinv = 1 ∧
    sh (Q.e₂ c) (A.map Q.e₂) + sh (Q.e₂ c) (B.map Q.e₂) * (PowerSeries.map Q.e₂ Y₀ * PowerSeries.C Q.sR) =
      ((W ^ N : Polynomial Q.R) : PowerSeries Q.R) * h ∧
    sh (Q.e₂ c) (A.map Q.e₂) - sh (Q.e₂ c) (B.map Q.e₂) * (PowerSeries.map Q.e₂ Y₀ * PowerSeries.C Q.sR) =
      (((W.map Q.sig) ^ N : Polynomial Q.R) : PowerSeries Q.R) * h' ∧
    (((X - C c) ^ e : ℤ_[p][X]).map Q.e₂).Monic ∧
    (((X - C c) ^ e : ℤ_[p][X]).map Q.e₂).comp (X + C (Q.e₂ c)) = X ^ e := by
  refine ⟨by rw [hA]; simp [Polynomial.map_add, Polynomial.map_mul], by rw [hB]; simp,
    ?_, ?_, ?_, ?_, ((monic_X_sub_C c).pow e).map _, ?_⟩
  · rw [sh_map_e₂, sh_map_e₂, hDen, Risch.Jac.Padic.sh_mul, sh_X_sub_C_pow, map_mul,
      ← Polynomial.polynomial_map_coe, Polynomial.map_pow, map_X]
  · rw [sh_map_e₂, ← map_mul, hWo, map_one]
  · have := conj_G_form (A := A) (B := B) (c := c) (Y₀ := Y₀) (Q := Q) 1
    rw [map_one, one_mul, one_mul] at this
    rw [this, hG]
  · have := conj_G_form (A := A) (B := B) (c := c) (Y₀ := Y₀) (Q := Q) (-1)
    simp only [map_neg, map_one, neg_mul, one_mul] at this
    rw [← hGm, sub_eq_add_neg, sub_eq_add_neg, ← this]
  · rw [map_e₂_X_sub_C_pow, pow_comp, sub_comp, X_comp, C_comp]; simp

/-- **A conjugate pair centre's `CentreOut`** (two discs). -/
noncomputable def conjOut (hp2 : p ≠ 2) {f A B A₁ B₁ Den Wo : ℤ_[p][X]} {c a : ℤ_[p]} {N g : ℕ}
    {U V : 𝕂[X]} {Y₀ Y₀inv Woinv : PowerSeries ℤ_[p]} {W : Polynomial Q.R}
    {h hinv h' hinv' : PowerSeries Q.R} {sinv : Q.R}
    (hY : sh c f = PowerSeries.C Q.a * Y₀ ^ 2) (hY₀ : Y₀ * Y₀inv = 1) (hs : Q.sR * sinv = 1)
    (hW : W.IsDistinguishedAt (IsLocalRing.maximalIdeal Q.R)) (ha : IsUnit a)
    (hA : A = C a * Den + C (p : ℤ_[p]) * A₁) (hB : B = C (p : ℤ_[p]) * B₁)
    (hDen : Den = (X - C c) ^ (N * W.natDegree) * Wo) (hWo : sh c Wo * Woinv = 1)
    (hh : h * hinv = 1) (hh' : h' * hinv' = 1)
    (hG : PowerSeries.map Q.e₂ (sh c A) + PowerSeries.map Q.e₂ (sh c B * Y₀) * PowerSeries.C Q.sR =
        ((W ^ N : Polynomial Q.R) : PowerSeries Q.R) * h)
    (hGm : PowerSeries.map Q.e₂ (sh c A) - PowerSeries.map Q.e₂ (sh c B * Y₀) * PowerSeries.C Q.sR =
        (((W.map Q.sig) ^ N : Polynomial Q.R) : PowerSeries Q.R) * h')
    (hWr : (W.map (algebraMap Q.R 𝕂)).roots = (U.roots.filter fun α => ‖α - ψ c‖ < 1 ∧
        ‖V.eval α - Q.s‖ < 1).map (fun α => α - ψ c))
    (hVr : ((W.map Q.sig).map (algebraMap Q.R 𝕂)).roots = (U.roots.filter fun α => ‖α - ψ c‖ < 1 ∧
        ‖V.eval α + Q.s‖ < 1).map (fun α => α - ψ c))
    (hcount : (U.roots.filter fun α => ‖α - ψ c‖ < 1).card = 2 * W.natDegree) :
    CentreOut f A₁ B₁ a N g U ((X - C c) ^ (N * W.natDegree)) Wo :=
  let e := N * W.natDegree
  let c' := Q.e₂ c
  let Y := PowerSeries.map Q.e₂ Y₀ * PowerSeries.C Q.sR
  let Yinv := PowerSeries.map Q.e₂ Y₀inv * PowerSeries.C sinv
  let Wi := PowerSeries.map Q.e₂ Woinv
  let δp : ℤ_[p][X] → Cp.Disc p := fun H => Cp.discOf
    (PowerSeries.map Q.κ₂ (sh c' (H.map Q.e₂) * Yinv)) ((W ^ N).map Q.κ₂) (X ^ e) (Q.κ₂ (Q.e₂ a))
    (PowerSeries.map Q.κ₂ h) (PowerSeries.map Q.κ₂ hinv) (PowerSeries.map Q.κ₂ (sh c' (Wo.map Q.e₂)))
    (PowerSeries.map Q.κ₂ Wi) (PowerSeries.map Q.κ₂ (sh c' (A₁.map Q.e₂) + sh c' (B₁.map Q.e₂) * Y))
  let δi : ℤ_[p][X] → Cp.Disc p := fun H => Cp.discOf
    (PowerSeries.map Q.κ₂ (sh c' (H.map Q.e₂) * -Yinv)) (((W.map Q.sig) ^ N).map Q.κ₂) (X ^ e)
    (Q.κ₂ (Q.e₂ a)) (PowerSeries.map Q.κ₂ h') (PowerSeries.map Q.κ₂ hinv')
    (PowerSeries.map Q.κ₂ (sh c' (Wo.map Q.e₂))) (PowerSeries.map Q.κ₂ Wi)
    (PowerSeries.map Q.κ₂ (sh c' (A₁.map Q.e₂) + sh c' (B₁.map Q.e₂) * -Y))
  { z0 := c
    nd := 2
    hnd := le_rfl
    disc := fun H d => if d = 0 then δp H else δi H
    hyp := fun H d _ => by
      obtain ⟨hA', hB', hDen', hWi', hG', hGm', hGcm, hGc⟩ := conj_inputs (e := e) hA hB hDen hWo hG hGm
      obtain ⟨hY', hYi⟩ := conj_Y_facts hY hY₀ hs
      have hc := conj_contrib (H := H.map Q.e₂) (isDistinguishedAt_pow_O2 hW N)
        (isDistinguishedAt_pow_O2 (Q.isDistinguishedAt_map_sig hW) N) (ha.map _) hY' hYi hA' hB' hDen'
        hWi' hh hh' hG' hGm' hGcm hGc
      by_cases hd : d = 0
      · simp only [hd, if_true]; exact hc.1
      · simp only [hd, if_false]; exact hc.2.1
    res := fun H j _ rr hrr => by
      obtain ⟨hA', hB', hDen', hWi', hG', hGm', hGcm, hGc⟩ := conj_inputs (e := e) hA hB hDen hWo hG hGm
      obtain ⟨hY', hYi⟩ := conj_Y_facts hY hY₀ hs
      have hc := conj_contrib (H := H.map Q.e₂) (isDistinguishedAt_pow_O2 hW N)
        (isDistinguishedAt_pow_O2 (Q.isDistinguishedAt_map_sig hW) N) (ha.map _) hY' hYi hA' hB' hDen'
        hWi' hh hh' hG' hGm' hGcm hGc
      have hrr' : (((X - C c) ^ e : ℤ_[p][X]).map Q.e₂) ^ j ∣
          C 2 * H.map Q.e₂ * (Risch.Jac.Padic.tr (A₁.map Q.e₂) (B₁.map Q.e₂) (f.map Q.e₂) j).2 -
            rr.map Q.e₂ * (Wo.map Q.e₂) ^ j := by
        have := Polynomial.map_dvd Q.e₂ hrr
        rw [← tr_map_poly] at *
        simpa [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, map_ofNat, e] using this
      have hres := hc.2.2 j (rr.map Q.e₂) hrr'
      rw [Finset.sum_filter, Fin.sum_univ_two]
      simp only [Fin.isValue, Fin.val_zero, Nat.ofNat_pos, if_true, Fin.val_one, Nat.one_lt_ofNat,
        Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, if_false]
      rw [hres, ι_κ₂_e₂, ← Polynomial.map_pow, Cp.resP_map Q.e₂ ((monic_X_sub_C c).pow e |>.pow j),
        ι_κ₂_e₂]
      rfl
    κ := 1
    hκ := by simp
    ℓ := ell0 W
    Δ := 2 * coordB W
    m := W.natDegree
    pos := (· + 1)
    hpos := fun x y hxy => by simpa using hxy
    col := fun H n => cω (toQ (sh c H * Y₀inv)) n
    hcol := fun j n => norm_cω_le (Risch.Jac.Padic.integral_toQ _) n
    hsupp := fun n hn => hsupp_conj hW.monic rfl hn
    hΔ1 := bdd_conj hp2 hW
    hcong := fun μ hμ hb => cong_conj hp2 hW hμ hb
    hsum := fun j => by
        obtain ⟨hA', hB', hDen', hWi', hG', hGm', hGcm, hGc⟩ := conj_inputs (e := e) hA hB hDen hWo hG hGm
        obtain ⟨hY', hYi⟩ := conj_Y_facts hY hY₀ hs
        have hc := conj_contrib (H := (X ^ j : ℤ_[p][X]).map Q.e₂) (isDistinguishedAt_pow_O2 hW N)
          (isDistinguishedAt_pow_O2 (Q.isDistinguishedAt_map_sig hW) N) (ha.map _) hY' hYi hA' hB' hDen'
          hWi' hh hh' hG' hGm' hGcm hGc
        have hsinv : ((sinv : Q.R) : 𝕂) * Q.s = 1 := by
          have := congrArg (fun x : Q.R => (x : 𝕂)) hs
          simpa [QP2.sR, mul_comm] using this
        have hω : sh c' ((X ^ j : ℤ_[p][X]).map Q.e₂) * Yinv =
            PowerSeries.C sinv * PowerSeries.map Q.e₂ (sh c (X ^ j) * Y₀inv) := by
          simp only [c', Yinv, sh_map_e₂, map_mul]; ring
        have key := lam_conj_pair (δp := δp (X ^ j)) (δi := δi (X ^ j)) hc.1 hc.2.1 hW (N := N)
          (ω₀ := sh c (X ^ j) * Y₀inv) hsinv
          (by show Cp.integ (Cp.toC (PowerSeries.map Q.κ₂ (sh c' ((X ^ j : ℤ_[p][X]).map Q.e₂) * Yinv))) = _
              rw [hω])
          (by show Cp.integ (Cp.toC (PowerSeries.map Q.κ₂ (sh c' ((X ^ j : ℤ_[p][X]).map Q.e₂) * -Yinv))) = _
              rw [mul_neg, hω])
          (e := e) (Polynomial.map_pow _ _) rfl (Polynomial.map_pow _ _) rfl
        exact key.1
    lam := fun j => by
        obtain ⟨hA', hB', hDen', hWi', hG', hGm', hGcm, hGc⟩ := conj_inputs (e := e) hA hB hDen hWo hG hGm
        obtain ⟨hY', hYi⟩ := conj_Y_facts hY hY₀ hs
        have hc := conj_contrib (H := (X ^ j : ℤ_[p][X]).map Q.e₂) (isDistinguishedAt_pow_O2 hW N)
          (isDistinguishedAt_pow_O2 (Q.isDistinguishedAt_map_sig hW) N) (ha.map _) hY' hYi hA' hB' hDen'
          hWi' hh hh' hG' hGm' hGcm hGc
        have hsinv : ((sinv : Q.R) : 𝕂) * Q.s = 1 := by
          have := congrArg (fun x : Q.R => (x : 𝕂)) hs
          simpa [QP2.sR, mul_comm] using this
        have hω : sh c' ((X ^ j : ℤ_[p][X]).map Q.e₂) * Yinv =
            PowerSeries.C sinv * PowerSeries.map Q.e₂ (sh c (X ^ j) * Y₀inv) := by
          simp only [c', Yinv, sh_map_e₂, map_mul]; ring
        have key := lam_conj_pair (δp := δp (X ^ j)) (δi := δi (X ^ j)) hc.1 hc.2.1 hW (N := N)
          (ω₀ := sh c (X ^ j) * Y₀inv) hsinv
          (by show Cp.integ (Cp.toC (PowerSeries.map Q.κ₂ (sh c' ((X ^ j : ℤ_[p][X]).map Q.e₂) * Yinv))) = _
              rw [hω])
          (by show Cp.integ (Cp.toC (PowerSeries.map Q.κ₂ (sh c' ((X ^ j : ℤ_[p][X]).map Q.e₂) * -Yinv))) = _
              rw [mul_neg, hω])
          (e := e) (Polynomial.map_pow _ _) rfl (Polynomial.map_pow _ _) rfl
        rw [Finset.sum_filter, Fin.sum_univ_two]
        simp only [Fin.isValue, Fin.val_zero, Nat.ofNat_pos, if_true, Fin.val_one, Nat.one_lt_ofNat,
          Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, if_false, one_mul]
        exact key.2
    U0 := 1
    u := Y₀inv
    hU0 := by simp
    hu := by
      have := congrArg PowerSeries.constantCoeff hY₀
      rw [map_mul, map_one] at this
      exact IsUnit.of_mul_eq_one_right _ this
    hstd := fun j l _ => col_pair c Y₀inv (X ^ j) l
    count := hcount
    step8 := fun hΔ => by
      have h2 : (2 : PowerSeries ℚ_[p]) ≠ 0 := by
        intro h0
        have := congrArg PowerSeries.constantCoeff h0
        rw [map_ofNat, map_zero] at this
        exact two_ne_zero this
      have hB : coordB W = 0 := (mul_eq_zero.1 hΔ).resolve_left h2
      have hσW : W.map Q.sig = W := map_sig_eq_of_coordB hB
      have h0 := step8_branches hp2 Q.norm_s hWr hVr (by rw [hσW])
      have hk : W.natDegree = 0 := by
        have := (IsAlgClosed.card_roots_eq_natDegree (k := 𝕂) (p := W.map (algebraMap Q.R 𝕂))).trans
          (natDegree_map_eq_of_injective (show Function.Injective (algebraMap Q.R 𝕂) from
            Subtype.val_injective) W)
        rw [hWr, Multiset.card_map, h0, Multiset.card_zero] at this
        omega
      rw [← Multiset.card_eq_zero, hcount, hk] }

end Risch.JacK.O2
