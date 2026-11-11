import Risch.Super.Explicit

/-!
# ADR 0019 S2: no poles at the used places ⇒ constant

The **used places** are the explicit places (`placeA`, `placeR`, `placeI`) rotated by every `n`-th
root of unity (`IsUsedS`). If `φ_q(w)` has no pole at every used place `q`, `w` is a constant
(`const_of_noPole`; the scope note's "no poles ⇒ constant"):
1. each component `psi(a_k)·y^k` of `w` has no pole at the explicit places: it is
   `(1/n)·Σ_j ζ^{−jk}·σ_{ζ^j}(w)` (`proj_eq_sum`), and `φ_p ∘ σ_ω = φ_{p.rot ω}` (`phi_rot`);
2. so `a_kⁿ·T^k ∈ C(x)` has no pole at any `x = α` and at `∞`, so it is a constant
   (`ratFunc_const`);
3. at a (simple) root of `T`, its order is `≡ k (mod n)`, so `a_k = 0` for `0 < k < n`;
4. `w = psi(a₀)` with `a₀` without poles: a constant.
The residue lemmas at the used places (`res_used`) are H5′'s other input.
-/

universe u

set_option linter.unusedSectionVars false

namespace Risch.Super

open Risch Risch.Run Risch.G0 Risch.Hyp Polynomial Laurent
open scoped Differential

variable {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L]
  [Algebra C L] {inp : SupInput}

lemma NoPole.of_powN {n : ℕ} (hn : 0 < n) {f : LaurentSeries C}
    (hf : NoPole (Risch.Super.powN hn f)) :
    NoPole f := fun m hm => by
  rw [← powN_coeff_mul hn]
  have h0 : (0 : ℤ) < n := by exact_mod_cast hn
  exact hf _ (Int.mul_neg_of_pos_of_neg h0 hm)

lemma NoPole.const_mul {f : LaurentSeries C} (hf : NoPole f) (a : C) :
    NoPole (algebraMap C (LaurentSeries C) a * f) := (noPole_algebraMap a).mul hf

lemma order_pow_laurent {f : LaurentSeries C} (hf : f ≠ 0) (k : ℕ) :
    (f ^ k).order = k * f.order := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, HahnSeries.order_mul (pow_ne_zero _ hf) hf, ih]; push_cast; ring

section Used

variable {c : SupCert} (hc : checkCurve inp c = true) (R : SupRealization inp C L)
include hc

/-- The used places: the explicit places, rotated by every `n`-th root of unity. -/
def IsUsedS (q : SPlace inp C) : Prop :=
  ∃ (ω : C) (hω : ω ^ inp.n = 1),
    (∃ α hα, q = (placeA hc α hα).rot ω hω) ∨ (∃ α hα, q = (placeR hc α hα).rot ω hω) ∨
      q = (placeI hc).rot ω hω

/-- The residue at a rotated place is the residue of the rotated element. -/
lemma SPlace.res_rot (p : SPlace inp C) (ω : C) (hω : ω ^ inp.n = 1) (z : L) :
    (p.rot ω hω).res hc R z = p.res hc R (R.sig hc ω hω z) := by
  rw [SPlace.res, SPlace.res, SPlace.phi_rot]; rfl

/-- `(c/T)·y^k dx` has no residue at the used places (`0 < k < n`, `n ∤ k·deg T`). -/
lemma res_used {cp : Lvl 0} (hp : isPoly cp = true) {k : ℕ} (hk : k ∈ ks inp)
    (hinf : infFree inp k = true) {q : SPlace inp C} (hq : IsUsedS hc q) :
    q.res hc R (R.ev cp / R.ev inp.T * R.y ^ k) = 0 := by
  have hk1 : 1 ≤ k := by simp [ks, List.mem_range'] at hk; omega
  have hinf' : (k * pdeg inp.T) % inp.n ≠ 0 := by simpa [infFree] using hinf
  have hsig : ∀ ω (hω : ω ^ inp.n = 1),
      R.sig hc ω hω (R.ev cp / R.ev inp.T * R.y ^ k) =
        algebraMap C L (ω ^ k) * (R.ev cp / R.ev inp.T * R.y ^ k) := fun ω hω => by
    rw [R.ev_eq, R.ev_eq, ← map_div₀, R.sig_mono]
  obtain ⟨ω, hω, ⟨α, hα, rfl⟩ | ⟨α, hα, rfl⟩ | rfl⟩ := hq
  · rw [SPlace.res_rot, hsig, SPlace.res_const_mul, res_placeA hc R α hα hp, mul_zero]
  · rw [SPlace.res_rot, hsig, SPlace.res_const_mul, res_placeR hc R α hα hp hk1, mul_zero]
  · rw [SPlace.res_rot, hsig, SPlace.res_const_mul, res_placeI hc R hinf', mul_zero]

/-- The explicit (unrotated) places. -/
def IsBase (q : SPlace inp C) : Prop :=
  (∃ α hα, q = placeA hc α hα) ∨ (∃ α hα, q = placeR hc α hα) ∨ q = placeI hc

lemma IsBase.rot_used {q : SPlace inp C} (hq : IsBase hc q) (ω : C) (hω : ω ^ inp.n = 1) :
    IsUsedS hc (q.rot ω hω) := by
  obtain ⟨α, hα, rfl⟩ | ⟨α, hα, rfl⟩ | rfl := hq
  · exact ⟨ω, hω, Or.inl ⟨α, hα, rfl⟩⟩
  · exact ⟨ω, hω, Or.inr (Or.inl ⟨α, hα, rfl⟩)⟩
  · exact ⟨ω, hω, Or.inr (Or.inr rfl)⟩

/-- A rational function without poles at the explicit places is a constant. -/
lemma ratFunc_const_of_places (r : RatFunc C)
    (h : ∀ q, IsBase hc q → NoPole (expand q.s q.hs r)) : ∃ γ, r = RatFunc.C γ := by
  have hn := n_pos hc
  apply ratFunc_const
  · intro α hr0
    refine (noPole_iff _).mp ?_ ((_root_.map_ne_zero _).mpr hr0)
    by_cases hα : (Tk (C := C) inp).eval α = 0
    · have h1 := h _ (Or.inr (Or.inl ⟨α, hα, rfl⟩))
      simp only [placeR] at h1
      rw [expand_powN hn (isTransc_shift α)] at h1
      exact h1.of_powN hn
    · have h1 := h _ (Or.inl ⟨α, hα, rfl⟩)
      simp only [placeA] at h1
      rw [expand_powN hn (isTransc_shift α)] at h1
      exact h1.of_powN hn
  · intro hr0
    refine (noPole_iff _).mp ?_ ((_root_.map_ne_zero _).mpr hr0)
    have h1 := h _ (Or.inr (Or.inr rfl))
    simp only [placeI] at h1
    rw [expand_powN hn isTransc_inv] at h1
    exact h1.of_powN hn

/-- `aⁿ·T^k` constant with `0 < k < n` forces `a = 0`: at a (simple) root of `T` its order is
`≡ k (mod n)`. -/
lemma eq_zero_of_pow_mul_Tc {a : RatFunc C} {k : ℕ} (hk1 : 1 ≤ k) (hk : k < inp.n) {γ : C}
    (hγ : a ^ inp.n * Tc inp ^ k = RatFunc.C γ) : a = 0 := by
  by_contra a0
  have hTk : (Tk (C := C) inp).natDegree ≠ 0 := by have := Tk_natDegree (C := C) hc; omega
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_root (Tk (C := C) inp) (by
    rw [Polynomial.degree_eq_natDegree (Tk_ne_zero hc)]; exact_mod_cast hTk)
  have hα' : (Tk (C := C) inp).eval α = 0 := hα
  set E := expand _ (isTransc_shift (C := C) α)
  have hEa : E (a) ≠ 0 := (_root_.map_ne_zero _).mpr a0
  have hγ0 : γ ≠ 0 := by
    rintro rfl
    rw [map_zero] at hγ
    exact mul_ne_zero (pow_ne_zero _ a0) (pow_ne_zero _ (Tc_ne_zero hc)) hγ
  have hET : E (Tc inp) = T * kap (taylor α (cofacT inp α)) := by
    rw [Tc_eq hc, expand_shift_poly, kap_taylor_Tk_root hc hα']
  have hcof : (kap (taylor α (cofacT (C := C) inp α))).order = 0 :=
    order_kap_eq_zero (by rw [taylor_coeff_zero]; exact cofacT_eval_ne hc hα')
  have hcof0 : kap (taylor α (cofacT (C := C) inp α)) ≠ 0 := kap_ne_zero fun h0 =>
    cofacT_eval_ne hc hα' (by
      rw [taylor_injective α (h0.trans (map_zero (taylor α)).symm)]; simp)
  have h := congrArg (fun f => (E f).order) hγ
  simp only [map_mul, map_pow, hET] at h
  rw [show E (RatFunc.C γ) = algebraMap C _ γ from Hyp.expand_C _ _ γ] at h
  rw [HahnSeries.order_mul (pow_ne_zero _ hEa) (pow_ne_zero _ (mul_ne_zero Hyp.T_ne_zero hcof0)),
    order_pow_laurent hEa, order_pow_laurent (mul_ne_zero Hyp.T_ne_zero hcof0),
    HahnSeries.order_mul Hyp.T_ne_zero hcof0, order_T, hcof, algebraMap_laurent,
    HahnSeries.order_C] at h
  have hdvd : (inp.n : ℤ) ∣ k := ⟨-(E (a)).order, by linarith⟩
  have := Int.le_of_dvd (by omega) hdvd
  omega

/-- **No poles at the used places ⇒ constant.** -/
theorem const_of_noPole {w : L} (hw : ∀ q, IsUsedS hc q → NoPole (q.phi hc R w)) :
    ∃ γ : C, w = algebraMap C L γ := by
  have hn := n_pos hc
  have hn3 := n_ge hc
  -- 1. every component has no pole at the explicit places
  have hcomp : ∀ k < inp.n, ∀ q, IsBase hc q →
      NoPole (q.phi hc R (R.psi (R.co hc w k) * R.y ^ k)) := by
    intro k hk q hq
    have hsum := congrArg (q.phi hc R) (R.proj_eq_sum hc w hk)
    rw [map_mul, map_natCast, map_sum] at hsum
    have hS : NoPole ((inp.n : LaurentSeries C) * q.phi hc R (R.psi (R.co hc w k) * R.y ^ k)) := by
      rw [hsum]
      apply noPole_sum
      intro j _
      rw [map_mul, SPlace.phi_algebraMap, ← RingHom.comp_apply, ← SPlace.phi_rot]
      exact (hw _ (hq.rot_used _ _ _)).const_mul _
    have hn0 : ((inp.n : ℕ) : C) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have e : q.phi hc R (R.psi (R.co hc w k) * R.y ^ k) =
        algebraMap C (LaurentSeries C) ((inp.n : C)⁻¹) *
          ((inp.n : LaurentSeries C) * q.phi hc R (R.psi (R.co hc w k) * R.y ^ k)) := by
      rw [← mul_assoc, ← map_natCast (algebraMap C (LaurentSeries C)), ← map_mul,
        inv_mul_cancel₀ hn0, map_one, one_mul]
    rw [e]; exact hS.const_mul _
  -- 2. `a_kⁿ·T^k` is a constant
  have hr : ∀ k < inp.n, ∃ γ, R.co hc w k ^ inp.n * Tc inp ^ k = RatFunc.C γ := by
    intro k hk
    apply ratFunc_const_of_places hc
    intro q hq
    have h1 := (hcomp k hk q hq).pow inp.n
    rw [← map_pow, mul_pow, ← pow_mul, mul_comm k, pow_mul, R.y_pow, ← map_pow, ← map_pow,
      ← map_mul, SPlace.phi_psi] at h1
    exact h1
  -- 3. `a_k = 0` for `0 < k < n`
  have hzero : ∀ k, 1 ≤ k → k < inp.n → R.co hc w k = 0 := fun k hk1 hk => by
    obtain ⟨γ, hγ⟩ := hr k hk
    exact eq_zero_of_pow_mul_Tc hc hk1 hk hγ
  -- 4. `w = psi(a₀)`, a constant
  have hw0 : w = R.psi (R.co hc w 0) := by
    conv_lhs => rw [R.decomp hc w]
    rw [Finset.sum_eq_single 0]
    · simp
    · intro k hk hk0
      rw [hzero k (by omega) (Finset.mem_range.mp hk), map_zero, zero_mul]
    · intro h; exact absurd (Finset.mem_range.mpr hn) h
  obtain ⟨γ, hγ⟩ := ratFunc_const_of_places hc (R.co hc w 0) fun q hq => by
    have := hcomp 0 hn q hq
    rwa [pow_zero, mul_one, SPlace.phi_psi] at this
  exact ⟨γ, by rw [hw0, hγ, R.psi_C]⟩

end Used

end Risch.Super
