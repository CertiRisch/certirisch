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
