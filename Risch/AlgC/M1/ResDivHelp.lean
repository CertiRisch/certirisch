import Risch.AlgC.M1.ResDivTheta

/-!
# ADR 0054 stage M1e: helpers for M1-S19's realization conjunct

`π ∣ D` for `factorQ`'s factors; `embR` and a `DPlace` on `ℚ[x]`; a support's single fibre passes
`checkSuppP`.
-/

namespace Risch.AlgC.M1

open CompPoly Risch Risch.GC Risch.G5 Risch.GCInt Polynomial IsDedekindDomain HahnSeries

local notation "tp" => CPolynomial.toPoly

lemma pi_dvd_factorQ {D : PQ} (hD : D ≠ 0) {pe : PQ × ℕ} (hpe : pe ∈ factorQ D) : tp pe.1 ∣ tp D := by
  obtain ⟨hexp, -, hfac⟩ := factorQ_spec D hD
  have ha : pe.2 ≠ 0 := Nat.one_le_iff_ne_zero.1 (hfac pe hpe).2.2
  have h1 : pe.1 ∣ ((factorQ D).map (fun qe => qe.1 ^ qe.2)).prod :=
    (dvd_pow_self pe.1 ha).trans (List.dvd_prod (List.mem_map.2 ⟨pe, hpe, rfl⟩))
  have h2 : pe.1 ∣ expandF D.leadingCoeff (factorQ D) := Dvd.dvd.mul_left h1 _
  rw [hexp] at h2
  obtain ⟨c, hc⟩ := h2
  exact ⟨tp c, by rw [hc, CPolynomial.toPoly_mul]⟩

lemma headD_eq_lget (l : List PQ) : l.headD 0 = lget l 0 := by
  cases l <;> rfl

lemma checkSuppP_single {C : Curve} {s : WSupp} (hs : checkSuppP C s = true) (k : ℕ) (hk : k < s.fins.length) :
    checkSuppP C ⟨[s.fins[k]], s.inf⟩ = true := by
  have hs' := hs
  unfold checkSuppP at hs' ⊢
  simp only [Bool.and_eq_true, List.all_eq_true] at hs' ⊢
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, -⟩ := hs'
  refine ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, fun fw hfw => ?_⟩, h5⟩, h6⟩, ?_⟩
  · rw [List.mem_singleton] at hfw; subst hfw; exact h4 _ (List.getElem_mem hk)
  · intro i hi j hj
    simp only [List.map_cons, List.map_nil, List.length_singleton, List.mem_range] at hi hj
    simp [show i = 0 by omega, show j = 0 by omega]

section
variable {inp : AlgInput} {Ck L : Type} [Field Ck] [CharZero Ck] [Field L] [Differential L] [Algebra Ck L]
  [CharZero L] [Fact (Irreducible inp.C.toPolyK)]

omit [CharZero Ck] in
lemma embR_ιA (R : AlgReal inp Ck L) (q : ℚ[X]) :
    embR R (algebraMap ℚ[X] (FF inp.C) q) = aeval R.x q := by
  rw [IsScalarTower.algebraMap_apply ℚ[X] (RatFunc ℚ) (FF inp.C), embR, AdjoinRoot.algebraMap_eq,
    AdjoinRoot.lift_of, algΦ₀_algebraMap]

lemma phi_embR_ιA (R : AlgReal inp Ck L) (p : DPlace Ck L) (q : ℚ[X]) :
    p.φ (embR R (algebraMap ℚ[X] (FF inp.C) q)) =
      q.eval₂ ((HahnSeries.C (Γ := ℤ) (R := Ck)).comp (algebraMap ℚ Ck)) (p.φ R.x) := by
  rw [embR_ιA, aeval_def, hom_eval₂]
  congr 1
  exact ratHom_eq _ _

end

end Risch.AlgC.M1
