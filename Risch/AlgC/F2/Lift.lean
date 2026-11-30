import Risch.AlgC.F2.Shift

/-!
# ADR 0056 stage F2d: Theorems 8.16–8.17 (GCL pp. 380–381)

* `dvd_normQ`: a monic `b` divides its norm in `ℚ(α)[z]` (through one `φ θ`, `map_dvd_map`).
* `irreducible_normQ` (Theorem 8.16 in the squarefree case): the norm of a monic irreducible `f`,
  when squarefree, is irreducible. If `Norm f = w·w'` with `w, w'` coprime and `f ∣ w`, then every
  conjugate `f^{φ θ}` divides `w`, so is coprime to `w'`, so `Norm f` is coprime to `w'`, so `w'` is a
  unit (GCL's proof concludes "`Π σᵢ(a) ∣ b`" from "each `σᵢ(a) ∣ b`", which needs the conjugates
  pairwise coprime; coprimality with `w'` does not).
-/

namespace Risch.AlgC.F2

open CompPoly Risch Risch.GC Risch.NumField Risch.AlgC Polynomial

local notation "tp" => CPolynomial.toPoly

variable {P : CompPoly.Extension.ExtensionParams ℚ} [Fact (Irreducible P.poly)]

local notation "ι" => algebraMap ℚ (LF P)

lemma rts_nonempty : ∃ θ, θ ∈ rts P := by
  apply Multiset.card_pos_iff_exists_mem.1
  rw [card_rts]; exact lt_of_lt_of_le (by norm_num) P.two_le

lemma isCoprime_multiset_prod_left {R : Type*} [CommSemiring R] {x : R} :
    ∀ (m : Multiset R), (∀ y ∈ m, IsCoprime y x) → IsCoprime m.prod x := by
  intro m
  induction m using Multiset.induction_on with
  | empty => intro _; rw [Multiset.prod_zero]; exact isCoprime_one_left
  | cons a m ih =>
    intro h
    rw [Multiset.prod_cons]
    exact (h a (Multiset.mem_cons_self _ _)).mul_left (ih fun y hy => h y (Multiset.mem_cons_of_mem hy))

/-- **A monic `b` divides its norm** in `ℚ(α)[z]`. -/
theorem dvd_normQ (b : Poly (NF P)) (hb : (tp b).Monic) : tp b ∣ tp (liftQ (P := P) (normQ b)) := by
  obtain ⟨θ, hθ⟩ := rts_nonempty (P := P)
  rw [← Polynomial.map_dvd_map (φ hθ) (φ hθ).injective hb, map_liftQ, normQ_map_eq_prod]
  exact Multiset.dvd_prod (Multiset.mem_map.2 ⟨⟨θ, hθ⟩, Multiset.mem_attach _ _, rfl⟩)

/-- The conjugates of a divisor of a rational polynomial divide it. -/
lemma map_dvd_of_dvd_map {f : Poly (NF P)} {w : ℚ[X]} (h : tp f ∣ w.map (algebraMap ℚ (NF P)))
    {θ : LF P} (hθ : θ ∈ rts P) : (tp f).map (φ hθ) ∣ w.map ι := by
  rw [← φ_comp_algebraMap hθ, ← Polynomial.map_map]; exact Polynomial.map_dvd _ h

/-- The norm is monic for a monic `b`. -/
lemma monic_normQ (b : Poly (NF P)) (hb : (tp b).Monic) : (tp (normQ b)).Monic := by
  have h : ((tp (normQ b)).map ι).Monic := by
    rw [normQ_map_eq_prod]
    exact Polynomial.monic_multiset_prod_of_monic _ _ fun θ _ => hb.map _
  rw [Polynomial.Monic, ← (algebraMap ℚ (LF P)).injective.eq_iff, map_one,
    ← Polynomial.leadingCoeff_map_of_injective (algebraMap ℚ (LF P)).injective]
  exact h

/-- **The core of Theorem 8.16.** If `Norm f = w·w'` with `w, w'` coprime and `f ∣ w`, then `w'` is a unit. -/
lemma isUnit_of_normQ_eq_mul {f : Poly (NF P)} {w w' : ℚ[X]} (hw : tp f ∣ w.map (algebraMap ℚ (NF P)))
    (hc : IsCoprime w w') (he : tp (normQ f) = w * w') : IsUnit w' := by
  rw [← Polynomial.isUnit_map ι]
  have hcL : IsCoprime (w.map ι) (w'.map ι) := hc.map (Polynomial.mapRingHom ι)
  have hN : IsCoprime ((tp (normQ f)).map ι) (w'.map ι) := by
    rw [normQ_map_eq_prod]
    refine isCoprime_multiset_prod_left _ fun y hy => ?_
    obtain ⟨θ, -, rfl⟩ := Multiset.mem_map.1 hy
    exact hcL.of_isCoprime_of_dvd_left (map_dvd_of_dvd_map hw θ.2)
  refine hN.isUnit_of_dvd' ?_ dvd_rfl
  rw [he, Polynomial.map_mul]; exact dvd_mul_left _ _

/-- **Theorem 8.16 (GCL p. 380), squarefree case.** The norm of a monic irreducible `f`, when
squarefree, is irreducible. -/
theorem irreducible_normQ (f : Poly (NF P)) (hf : (tp f).Monic) (hirr : Irreducible (tp f))
    (hsq : Squarefree (tp (normQ f))) : Irreducible (tp (normQ f)) := by
  have hdvd : tp f ∣ (tp (normQ f)).map (algebraMap ℚ (NF P)) := by
    rw [← toPoly_liftQ]; exact dvd_normQ f hf
  refine irreducible_iff.2 ⟨fun hu => ?_, fun u v huv => ?_⟩
  · obtain ⟨θ, hθ⟩ := rts_nonempty (P := P)
    have h1 : IsUnit ((tp (normQ f)).map ι) := hu.map (Polynomial.mapRingHom ι)
    have h2 : (tp f).map (φ hθ) ∣ (tp (normQ f)).map ι := map_dvd_of_dvd_map hdvd hθ
    exact hirr.not_isUnit ((Polynomial.isUnit_map (φ hθ)).1 (isUnit_of_dvd_unit h2 h1))
  · have hc : IsCoprime u v := (squarefree_mul_iff.1 (huv ▸ hsq)).1.isCoprime
    rw [huv, Polynomial.map_mul] at hdvd
    rcases hirr.prime.dvd_or_dvd hdvd with h | h
    · exact Or.inr (isUnit_of_normQ_eq_mul h hc huv)
    · exact Or.inl (isUnit_of_normQ_eq_mul h hc.symm (by rw [huv, mul_comm]))

end Risch.AlgC.F2
