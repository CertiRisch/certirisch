import Risch.AlgC.M3.FibreInf3
import Risch.AlgC.M3.NonWeier3

/-!
# ADR 0060 stage S2: the arithmetic of the data at infinity on K1

**Cyclic-specific.** For `yⁿ = T` with `d = deg T ≤ nE`, `r = nE − d`, `g = gcd(n, d)`, `e = n/g`,
`r' = r/g`: `g ∣ r`, `e·g = n`, `r'·g = r`, `gcd(r', e) = 1`; when `e ≥ 2`, `a = r'⁻¹ mod e` gives
`a·r' = b·e + 1`; and the exponents `⌊i·r/n⌋` of `biInf` at the multiples of `e` are `k·r'`.
-/

namespace Risch.AlgC.M3

open CompPoly Risch Risch.GC Risch.GCInt Risch.G5 Risch.AlgC Risch.AlgC.M1

/-- The pure arithmetic of the data at infinity. -/
lemma inf3_arith {n d E : ℕ} (hn2 : 2 ≤ n) (hdk : d ≤ n * E) :
    let r := n * E - d
    let g := Nat.gcd n d
    let e := n / g
    let r' := r / g
    1 ≤ g ∧ e * g = n ∧ r' * g = r ∧ 1 ≤ e ∧ Nat.Coprime r' e ∧
      (2 ≤ e → invMod r' e < e ∧ invMod r' e * r' = (invMod r' e * r' - 1) / e * e + 1) ∧
      (∀ k, (k * e) * r / n = k * r') := by
  intro r g e r'
  have hg1 : 1 ≤ g := Nat.pos_of_ne_zero (fun h0 => by
    have := Nat.eq_zero_of_gcd_eq_zero_left h0; omega)
  have hgn : g ∣ n := Nat.gcd_dvd_left n d
  have hgd : g ∣ d := Nat.gcd_dvd_right n d
  have hgr : g ∣ r := Nat.dvd_sub (Dvd.dvd.mul_right hgn _) hgd
  have heg : e * g = n := Nat.div_mul_cancel hgn
  have hrg : r' * g = r := Nat.div_mul_cancel hgr
  have he1 : 1 ≤ e := Nat.pos_of_ne_zero (fun h0 => by rw [h0, zero_mul] at heg; omega)
  -- `gcd(r, n) = g`
  have hgcd_rn : Nat.gcd r n = g := by
    apply Nat.dvd_antisymm
    · refine Nat.dvd_gcd (Nat.gcd_dvd_right r n) ?_
      have h1 : Nat.gcd r n ∣ n * E := Dvd.dvd.mul_right (Nat.gcd_dvd_right r n) _
      have h2 : d = n * E - r := by omega
      rw [h2]; exact Nat.dvd_sub h1 (Nat.gcd_dvd_left r n)
    · exact Nat.dvd_gcd hgr hgn
  have hcop : Nat.Coprime r' e := by
    have h := Nat.gcd_mul_right r' g e
    rw [hrg, heg, hgcd_rn] at h
    have : Nat.gcd r' e * g = 1 * g := by rw [one_mul]; exact h.symm
    exact Nat.eq_of_mul_eq_mul_right (by omega) this
  refine ⟨hg1, heg, hrg, he1, hcop, fun he2 => ?_, fun k => ?_⟩
  · obtain ⟨ha, har⟩ := invMod_spec he2 hcop
    refine ⟨ha, ?_⟩
    set a := invMod r' e
    have h2 : a * r' = e * (a * r' / e) + 1 := by have := Nat.div_add_mod (a * r') e; omega
    have h3 : (a * r' - 1) / e = a * r' / e := by
      rw [show a * r' - 1 = e * (a * r' / e) by omega, Nat.mul_div_cancel_left _ (by omega)]
    rw [h3]; linarith
  · rw [← heg, ← hrg, show k * e * (r' * g) = (k * r') * (e * g) by ring,
      Nat.mul_div_cancel _ (by rw [heg]; omega)]

/-- **The data at infinity on K1.** -/
lemma infData3_facts {C : Curve} (h : kumSqf C = true) :
    ∃ T : PQ, superF C = some T ∧ 2 ≤ C.n ∧ 2 ≤ T.natDegree ∧ T.natDegree ≤ C.n * C.infExp ∧
      infData3 C = ⟨C.n, Nat.gcd C.n T.natDegree, C.n / Nat.gcd C.n T.natDegree,
        C.n * C.infExp - T.natDegree, (C.n * C.infExp - T.natDegree) / Nat.gcd C.n T.natDegree,
        invMod ((C.n * C.infExp - T.natDegree) / Nat.gcd C.n T.natDegree) (C.n / Nat.gcd C.n T.natDegree),
        (invMod ((C.n * C.infExp - T.natDegree) / Nat.gcd C.n T.natDegree) (C.n / Nat.gcd C.n T.natDegree) *
          ((C.n * C.infExp - T.natDegree) / Nat.gcd C.n T.natDegree) - 1) / (C.n / Nat.gcd C.n T.natDegree),
        T.leadingCoeff, -(C.atInf.low.getD 0 0),
        ((List.range C.n).map fun i => i * (C.n * C.infExp - T.natDegree) / C.n).sum, C.infExp⟩ := by
  cases hT : superF C with
  | none => simp [kumSqf, hT] at h
  | some T =>
    obtain ⟨hn2, -, hd2⟩ := Risch.AlgC.M2.kumSqf_shape h hT
    obtain ⟨-, -, hT0⟩ := superF_valid hT
    have hdk : T.natDegree ≤ C.n * C.infExp := by
      have := natDegree_le_infExp C 0 (by omega)
      have hl : C.low.getD 0 0 = -T := by rw [hT0, neg_neg]
      rw [hl, CPolynomial.toPoly_neg, Polynomial.natDegree_neg, ← CPolynomial.natDegree_toPoly,
        Nat.sub_zero] at this
      exact this
    exact ⟨T, rfl, hn2, hd2, hdk, by simp [infData3, hT]⟩

lemma invMod_one (r : ℕ) : invMod r 1 = 0 := by simp [invMod]

/-- **The context of a place at infinity on K1:** every fact the place check reads, for
`D = infData3 C`. -/
lemma inf3_ctx {C : Curve} (h : kumSqf C = true) :
    2 ≤ (infData3 C).n ∧ (infData3 C).n = C.n ∧ 1 ≤ (infData3 C).e ∧
    (infData3 C).e * (infData3 C).g = (infData3 C).n ∧ (infData3 C).r' * (infData3 C).g = (infData3 C).r ∧
    (2 ≤ (infData3 C).e → (infData3 C).a < (infData3 C).e ∧
      (infData3 C).a * (infData3 C).r' = (infData3 C).b * (infData3 C).e + 1) ∧
    ((infData3 C).e = 1 → (infData3 C).a = 0) ∧
    (∀ m < (infData3 C).r, (CPolynomial.toPoly (infData3 C).U).coeff m = 0) ∧
    (CPolynomial.toPoly (infData3 C).U).coeff (infData3 C).r = (infData3 C).ℓ ∧ (infData3 C).ℓ ≠ 0 ∧
    (infData3 C).r' ≤ (infData3 C).r ∧ (infData3 C).r < infN3 (infData3 C) ∧
    superF C.atInf = some (infData3 C).U ∧
    (∀ k < C.n, CPolynomial.toPoly (lget (biInf C).den k) = Polynomial.X ^ (k * (infData3 C).r / C.n)) ∧
    (infData3 C).sumA = ((List.range C.n).map fun i => i * (infData3 C).r / C.n).sum ∧
    (∀ k, k * (infData3 C).e * (infData3 C).r / C.n = k * (infData3 C).r') ∧
    (infData3 C).E = C.infExp := by
  obtain ⟨T, hT, hn2, hd2, hdk, hD⟩ := infData3_facts h
  obtain ⟨hg1, heg, hrg, he1, -, hinv, hmul⟩ := inf3_arith (E := C.infExp) hn2 hdk
  rw [hD]
  have hℓ : T.leadingCoeff ≠ 0 := by
    intro h0
    rw [CPolynomial.leadingCoeff_toPoly, Polynomial.leadingCoeff_eq_zero] at h0
    have := congrArg Polynomial.natDegree h0
    rw [← CPolynomial.natDegree_toPoly, Polynomial.natDegree_zero] at this
    omega
  have hUc := coeff_U_atInf hT
  refine ⟨hn2, rfl, he1, heg, hrg, fun he2 => ⟨(hinv he2).1, ?_⟩, fun he => ?_, fun m hm => ?_, ?_, hℓ,
    ?_, ?_, superF_atInf hT, fun k hk => ?_, rfl, hmul, rfl⟩
  · have := (hinv he2).2; simp only at this ⊢; omega
  · simp only at he ⊢; rw [he]; exact invMod_one _
  · simp only at hm ⊢
    rw [hUc, if_pos (by omega)]
    apply Polynomial.coeff_eq_zero_of_natDegree_lt
    rw [← CPolynomial.natDegree_toPoly]; omega
  · simp only
    rw [hUc, if_pos (by omega), show C.n * C.infExp - (C.n * C.infExp - T.natDegree) = T.natDegree by omega,
      CPolynomial.natDegree_toPoly, ← Polynomial.leadingCoeff, CPolynomial.leadingCoeff_toPoly]
  · simp only
    exact Nat.div_le_self _ _
  · simp only [infN3]; omega
  · have : lget (biInf C).den k = pX ^ (k * (C.n * C.infExp - T.natDegree) / C.n) := by
      simp [biInf, infA, hT, lget, List.getD_eq_getElem?_getD, hk]
    simp only
    rw [this, pX, CPolynomial.toPoly_pow, CPolynomial.X_toPoly]

/-- **M1-S4c at infinity on K1** (ADR 0060 S2; no new definition): `mcInf` passes (c0)–(c1) on `biInf`
for every K1 curve, any `gcd(n, deg T)`. From milestone 1's `checkC01_mcInf_of`, generalized in place;
the irreducibility of `yⁿ − T` is the cyclic-specific input (`checkEis_eisOf_kum`). -/
theorem checkC01_mcInf3 (C : Curve) (h : kumSqf C = true) :
    checkC01 C.atInf (biInf C) (mcInf C) = true := by
  cases hT : superF C with
  | none => simp [kumSqf, hT] at h
  | some T =>
    haveI : Fact (Irreducible C.toPolyK) := ⟨irreducible_of_checkEis' C _ (checkEis_eisOf_kum C h)⟩
    exact checkC01_mcInf_of hT

end Risch.AlgC.M3
