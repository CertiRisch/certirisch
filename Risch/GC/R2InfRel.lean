import Risch.GC.R2Accept
import Risch.GC.R2Decide
import Risch.GC.R2RefuseSound

/-!
# C1 T9 (part): the producer's `infElt` satisfies the acceptance check's `deltaRelJ` (ADR 0065 §11.4, §11.5)

`checkAccept`'s last clause relates the finite basis element `B_j` and the element at infinity `Bi_j` by
`Bi_j = t^{δ_j}·φ(B_j)` coefficientwise (`deltaRelJ`). The producer builds `Bi_j = infElt E n (W1_j) δ_j`. This file
proves `deltaRelJ E n e.1 e.2 (infElt E n e δ).1 (infElt E n e δ).2 δ = true` for any element `e` with a nonzero
denominator: first for the pre-normalized pair (`preInf`), then through `eltNorm` (division by a common divisor and
a constant scaling, which `deltaRelJ`'s cross-multiplied form ignores).
-/

namespace Risch.GC.R2

open CompPoly Polynomial

variable {K : Type} [Field K] [DecidableEq K]

local notation "tp" => CPolynomial.toPoly

/-! ## `reflect` at a larger length -/

lemma reflect_shift (p : Polynomial K) {k N : ℕ} (hp : p.natDegree ≤ k) (hk : k ≤ N) :
    reflect N p = X ^ (N - k) * reflect k p := by
  ext i
  rw [coeff_reflect, coeff_X_pow_mul']
  by_cases hiN : i ≤ N
  · rw [revAt_le hiN]
    split_ifs with h1
    · rw [coeff_reflect, revAt_le (by omega)]; congr 1; omega
    · exact coeff_eq_zero_of_natDegree_lt (by omega)
  · have h1 : (revAt N) i = i := revAt_eq_self_of_lt (by omega)
    rw [h1, coeff_eq_zero_of_natDegree_lt (by omega), if_pos (by omega), coeff_reflect]
    have h2 : (revAt k) (i - (N - k)) = i - (N - k) := revAt_eq_self_of_lt (by omega)
    rw [h2, coeff_eq_zero_of_natDegree_lt (by omega)]

lemma tp_recip_shift (a : Poly K) {N : ℕ} (ha : a.natDegree ≤ N) :
    tp (recip a N) = X ^ (N - a.natDegree) * tp (recip a a.natDegree) := by
  rw [tp_recip a N ha, tp_recip a a.natDegree le_rfl, ← CPolynomial.toPoly_natDegree,
    reflect_shift _ (le_refl _) (by rwa [CPolynomial.toPoly_natDegree])]

/-! ## List folds -/

lemma foldl_max_ge (l : List ℕ) (a : ℕ) : a ≤ l.foldl max a ∧ ∀ x ∈ l, x ≤ l.foldl max a := by
  induction l generalizing a with
  | nil => simp
  | cons b l ih =>
    simp only [List.foldl_cons, List.mem_cons, forall_eq_or_imp]
    obtain ⟨h1, h2⟩ := ih (max a b)
    exact ⟨le_trans (le_max_left _ _) h1, le_trans (le_max_right _ _) h1, h2⟩

lemma foldl_min_le (l : List ℤ) (a : ℤ) : l.foldl min a ≤ a ∧ ∀ x ∈ l, l.foldl min a ≤ x := by
  induction l generalizing a with
  | nil => simp
  | cons b l ih =>
    simp only [List.foldl_cons, List.mem_cons, forall_eq_or_imp]
    obtain ⟨h1, h2⟩ := ih (min a b)
    exact ⟨le_trans h1 (min_le_left _ _), le_trans h1 (min_le_right _ _), h2⟩

lemma foldl_Q_const (l : List (TF K)) (q a : Poly K) (h : ∀ f ∈ l, f.Q = q) :
    l.foldl (fun acc f => acc * f.Q) a = a * q ^ l.length := by
  induction l generalizing a with
  | nil => simp
  | cons b l ih =>
    rw [List.foldl_cons, ih _ (fun f hf => h f (by simp [hf])), h b (by simp), List.length_cons, pow_succ]
    ring

/-! ## The pre-normalized element at infinity -/

/-- The pair `infElt` normalizes. -/
def preInf (E n : ℕ) (e : Elt K) (δ : ℤ) : Elt K :=
  let tg := (toInf E n e.1 e.2).map fun f => (⟨f.P, f.Q, f.s + δ⟩ : TF K)
  let smin := (tg.map (·.s)).foldl min 0
  let Qall := tg.foldl (fun acc f => acc * f.Q) 1
  (tg.map (fun f => f.P * (Qall / f.Q) * pXK ^ (f.s - smin).toNat), Qall * pXK ^ (-smin).toNat)

lemma infElt_eq (E n : ℕ) (e : Elt K) (δ : ℤ) : infElt E n e δ = eltNorm (preInf E n e δ) := rfl

lemma toInf_length (E n : ℕ) (num : List (Poly K)) (den : Poly K) : (toInf E n num den).length = n := by
  simp [toInf]

lemma toInf_getD (E n : ℕ) (num : List (Poly K)) (den : Poly K) (r : ℕ) (hr : r < n) :
    (toInf E n num den).getD r ⟨0, 1, 0⟩ =
      ⟨recip (lget num r) (lget num r).natDegree, recip den den.natDegree,
        -((lget num r).natDegree : ℤ) + den.natDegree - (E * r : ℕ)⟩ := by
  simp only [toInf, atInvT, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hr,
    Option.map_some, Option.getD_some]
  congr 1; ring

lemma toInf_Q (E n : ℕ) (num : List (Poly K)) (den : Poly K) :
    ∀ f ∈ toInf E n num den, f.Q = recip den den.natDegree := by
  intro f hf
  simp only [toInf, atInvT, List.mem_map, List.mem_range] at hf
  obtain ⟨r, _, rfl⟩ := hf
  rfl

lemma natDegree_le_N (num : List (Poly K)) (den : Poly K) (r : ℕ) :
    (lget num r).natDegree ≤ (num.map (·.natDegree)).foldl max den.natDegree ∧
      den.natDegree ≤ (num.map (·.natDegree)).foldl max den.natDegree := by
  obtain ⟨h1, h2⟩ := foldl_max_ge (num.map (·.natDegree)) den.natDegree
  refine ⟨?_, h1⟩
  by_cases hr : r < num.length
  · have : lget num r = num[r] := by simp [lget, List.getD_eq_getElem?_getD, hr]
    rw [this]; exact h2 _ (List.mem_map.2 ⟨_, List.getElem_mem hr, rfl⟩)
  · have : lget num r = 0 := by
      simp only [lget, List.getD_eq_getElem?_getD]; rw [List.getElem?_eq_none_iff.2 (by omega)]; rfl
    rw [this, CPolynomial.natDegree_zero]; exact Nat.zero_le _

/-- **The pre-normalized element at infinity satisfies `deltaRelJ`.** -/
theorem preInf_rel (E n : ℕ) (e : Elt K) (δ : ℤ) (hd : e.2 ≠ 0) :
    AC.deltaRelJ E n e.1 e.2 (preInf E n e δ).1 (preInf E n e δ).2 δ = true := by
  obtain ⟨num, den⟩ := e
  simp only at hd ⊢
  unfold AC.deltaRelJ
  simp only [List.all_eq_true, List.mem_range, beq_iff_eq]
  intro r hr
  set N := (num.map (·.natDegree)).foldl max den.natDegree with hN
  set dq := recip den den.natDegree with hdq
  set tg := (toInf E n num den).map fun f => (⟨f.P, f.Q, f.s + δ⟩ : TF K) with htg
  have htgl : tg.length = n := by simp [htg, toInf_length]
  have htgQ : ∀ f ∈ tg, f.Q = dq := by
    intro f hf; simp only [htg, List.mem_map] at hf; obtain ⟨g, hg, rfl⟩ := hf; exact toInf_Q E n num den g hg
  set smin := (tg.map (·.s)).foldl min 0 with hsmin
  obtain ⟨hs0, hsle⟩ := foldl_min_le (tg.map (·.s)) 0
  have hQall : tg.foldl (fun acc f => acc * f.Q) 1 = dq ^ n := by
    rw [foldl_Q_const tg dq 1 htgQ, htgl, one_mul]
  have hget : tg.getD r ⟨0, 1, 0⟩ = ⟨recip (lget num r) (lget num r).natDegree, dq,
      -((lget num r).natDegree : ℤ) + den.natDegree - (E * r : ℕ) + δ⟩ := by
    have := toInf_getD E n num den r hr
    simp only [htg, List.getD_eq_getElem?_getD, List.getElem?_map] at this ⊢
    rw [List.getElem?_eq_getElem (by rw [toInf_length]; exact hr)] at this ⊢
    simp only [Option.map_some, Option.getD_some] at this ⊢
    rw [this]
  set sr := -((lget num r).natDegree : ℤ) + den.natDegree - (E * r : ℕ) + δ with hsr
  have hsr_ge : smin ≤ sr := by
    have hm : sr ∈ tg.map (·.s) := by
      rw [List.mem_map]; refine ⟨tg.getD r ⟨0, 1, 0⟩, ?_, by rw [hget]⟩
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [htgl]; exact hr)]
      exact List.getElem_mem _
    exact hsle _ hm
  have hnumi : lget (preInf E n (num, den) δ).1 r =
      recip (lget num r) (lget num r).natDegree * (dq ^ n / dq) * pXK ^ (sr - smin).toNat := by
    show lget (tg.map (fun f => f.P * (tg.foldl (fun acc f => acc * f.Q) 1 / f.Q) * pXK ^ (f.s - smin).toNat)) r = _
    rw [hQall]
    simp only [lget, List.getD_eq_getElem?_getD, List.getElem?_map]
    rw [List.getElem?_eq_getElem (by rw [htgl]; exact hr)]
    simp only [Option.map_some, Option.getD_some]
    have h2 : tg[r]'(by rw [htgl]; exact hr) = tg.getD r ⟨0, 1, 0⟩ := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [htgl]; exact hr)]; rfl
    rw [h2, hget]; rfl
  have hdeni : (preInf E n (num, den) δ).2 = dq ^ n * pXK ^ (-smin).toNat := by
    show tg.foldl (fun acc f => acc * f.Q) 1 * pXK ^ (-smin).toNat = _
    rw [hQall]
  rw [hnumi, hdeni]
  obtain ⟨hNn, hNd⟩ := natDegree_le_N num den r
  have hdq0 : tp dq ≠ 0 := by
    rw [hdq, tp_recip den _ le_rfl]
    intro h0; apply hd
    apply CPolynomial.toPoly_injective
    rw [CPolynomial.toPoly_zero]
    exact (Polynomial.reflect_eq_zero_iff).1 h0
  have hn1 : 1 ≤ n := by omega
  have hdiv : tp (dq ^ n / dq) = tp dq ^ (n - 1) := by
    rw [show dq ^ n / dq = (dq ^ n).div dq from rfl, CPolynomial.div_toPoly_eq_div, CPolynomial.toPoly_pow,
      show n = (n - 1) + 1 from by omega, pow_succ, Nat.add_sub_cancel]
    rw [EuclideanDomain.mul_div_assoc _ (dvd_refl _), EuclideanDomain.div_self hdq0, mul_one]
  set a : ℤ := δ - ((E * r : ℕ) : ℤ) with ha
  have key : (N - (lget num r).natDegree) + (-smin).toNat + a.toNat =
      (sr - smin).toNat + (N - den.natDegree) + (-a).toNat := by
    simp only [hsr, ha] at *; omega
  apply CPolynomial.toPoly_injective
  simp only [CPolynomial.toPoly_mul, CPolynomial.toPoly_pow, CPolynomial.X_toPoly, pXK, hdiv]
  rw [tp_recip_shift _ hNn, tp_recip_shift den hNd, ← hdq]
  set Pr := tp (recip (lget num r) (lget num r).natDegree)
  calc X ^ (N - (lget num r).natDegree) * Pr * (tp dq ^ n * X ^ (-smin).toNat) * X ^ a.toNat
      = Pr * tp dq ^ n * X ^ ((N - (lget num r).natDegree) + (-smin).toNat + a.toNat) := by
        rw [pow_add, pow_add]; ring
    _ = Pr * tp dq ^ n * X ^ ((sr - smin).toNat + (N - den.natDegree) + (-a).toNat) := by rw [key]
    _ = Pr * tp dq ^ (n - 1) * X ^ (sr - smin).toNat * (X ^ (N - den.natDegree) * tp dq) * X ^ (-a).toNat := by
        rw [pow_add, pow_add, show tp dq ^ n = tp dq ^ (n - 1) * tp dq from by
          rw [← pow_succ, Nat.sub_add_cancel hn1]]
        ring

/-! ## `eltNorm` keeps the relation -/

lemma foldl_gcd_dvd (l : List (Poly K)) (a : Poly K) :
    tp (l.foldl (fun acc x => (gcdB acc x).1) a) ∣ tp a ∧
      ∀ x ∈ l, tp (l.foldl (fun acc x => (gcdB acc x).1) a) ∣ tp x := by
  induction l generalizing a with
  | nil => simp
  | cons b l ih =>
    simp only [List.foldl_cons, List.mem_cons, forall_eq_or_imp]
    obtain ⟨h1, h2⟩ := ih (gcdB a b).1
    exact ⟨h1.trans (gcdB_dvd_left a b), h1.trans (gcdB_dvd_right a b), h2⟩

lemma tp_div_mul_cancel {a g : Poly K} (hg : tp g ≠ 0) (h : tp g ∣ tp a) : tp (a / g) * tp g = tp a := by
  rw [show a / g = a.div g from rfl, CPolynomial.div_toPoly_eq_div, mul_comm, EuclideanDomain.mul_div_cancel' hg h]

/-- **`deltaRelJ` ignores `eltNorm`** on its second pair (a common divisor and a constant). -/
theorem deltaRelJ_eltNorm (E n : ℕ) (num : List (Poly K)) (den : Poly K) (e : Elt K) (δ : ℤ)
    (h : AC.deltaRelJ E n num den e.1 e.2 δ = true) :
    AC.deltaRelJ E n num den (eltNorm e).1 (eltNorm e).2 δ = true := by
  obtain ⟨u, d0⟩ := e
  unfold AC.deltaRelJ at h ⊢
  simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at h ⊢
  intro r hr
  have hr' := h r hr
  set g0 := u.foldl (fun acc x => (gcdB acc x).1) d0 with hg0
  obtain ⟨hgd, hgu⟩ := foldl_gcd_dvd u d0
  set g := if g0 = 0 then 1 else g0 with hg
  have hg0' : tp g ≠ 0 := by
    rw [hg]; split_ifs with h0
    · rw [CPolynomial.toPoly_one]; exact one_ne_zero
    · intro h1; exact h0 (CPolynomial.toPoly_injective (by rw [h1, CPolynomial.toPoly_zero]))
  have hgd' : tp g ∣ tp d0 := by
    rw [hg]; split_ifs with h0
    · rw [CPolynomial.toPoly_one]; exact one_dvd _
    · exact hgd
  have hgu' : tp g ∣ tp (lget u r) := by
    rw [hg]; split_ifs with h0
    · rw [CPolynomial.toPoly_one]; exact one_dvd _
    · by_cases hrl : r < u.length
      · have : lget u r = u[r] := by simp [lget, List.getD_eq_getElem?_getD, hrl]
        rw [this]; exact hgu _ (List.getElem_mem hrl)
      · have : lget u r = 0 := by
          simp only [lget, List.getD_eq_getElem?_getD]; rw [List.getElem?_eq_none_iff.2 (by omega)]; rfl
        rw [this, CPolynomial.toPoly_zero]; exact dvd_zero _
  set c := CPolynomial.C (d0 / g).leadingCoeff⁻¹ with hc
  have hnorm1 : lget (eltNorm (u, d0)).1 r = lget u r / g * c := by
    show lget ((u.map (· / g)).map (· * c)) r = _
    simp only [lget, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases hx : u[r]? with
    | none =>
      simp only [Option.map_none, Option.getD_none]
      apply CPolynomial.toPoly_injective
      rw [CPolynomial.toPoly_zero, CPolynomial.toPoly_mul, show (0 : Poly K) / g = (0 : Poly K).div g from rfl,
        CPolynomial.div_toPoly_eq_div, CPolynomial.toPoly_zero, EuclideanDomain.zero_div, zero_mul]
    | some x => rfl
  have hnorm2 : (eltNorm (u, d0)).2 = d0 / g * c := rfl
  rw [hnorm1, hnorm2]
  have ha := congrArg tp hr'
  apply CPolynomial.toPoly_injective
  simp only [CPolynomial.toPoly_mul] at ha ⊢
  apply mul_right_cancel₀ hg0'
  have e1 := tp_div_mul_cancel hg0' hgd'
  have e2 := tp_div_mul_cancel hg0' hgu'
  calc tp (recip (lget num r) _) * (tp (d0 / g) * tp c) * tp (pXK ^ _) * tp g
      = tp c * (tp (recip (lget num r) _) * (tp (d0 / g) * tp g) * tp (pXK ^ _)) := by ring
    _ = tp c * (tp (lget u r) * tp (recip den _) * tp (pXK ^ _)) := by rw [e1, ha]
    _ = tp (lget u r / g) * tp c * tp (recip den _) * tp (pXK ^ _) * tp g := by rw [← e2]; ring

/-- **The producer's element at infinity satisfies `deltaRelJ`** (for a nonzero denominator). -/
theorem infElt_rel (E n : ℕ) (e : Elt K) (δ : ℤ) (hd : e.2 ≠ 0) :
    AC.deltaRelJ E n e.1 e.2 (infElt E n e δ).1 (infElt E n e δ).2 δ = true := by
  rw [infElt_eq]; exact deltaRelJ_eltNorm E n e.1 e.2 _ δ (preInf_rel E n e δ hd)

end Risch.GC.R2
