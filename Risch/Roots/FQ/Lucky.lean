import Risch.Roots.FQ.Repr
import Mathlib.Algebra.MvPolynomial.Funext

/-!
# ADR 0059 stage 59-F3: lucky points (R-S5)

The cleared polynomial `P = polyZ ps` over `ℤ[c]` has the degree of `S` and, when `S` is coprime to
`S′` over `FQ k`, a nonzero resultant `r = Res(P, P′)` (`resultant_polyZ_ne_zero`: in the fraction
field `P = Δ·S`). At an integer point `a` with `lc(P)(a)·r(a) ≠ 0` the specialization keeps its
degree and `Res(Pₐ, Pₐ′) = r(a) ≠ 0`, so it is squarefree: `a` is lucky (`luckyB_of_eval`). Such a
point exists (`MvPolynomial.funext` over `ℤ`) and `pt` reaches it (`pt_surj`): R-S5. R-S19 (the fast
path's liveness) uses the same `luckyB_of_eval` on a finite grid.
-/

set_option autoImplicit false

namespace Risch.Roots

open CompPoly Risch.FF Risch.FF.FQ

section Gcd
variable {F : Type} [Field F] [DecidableEq F]

/-- `gcdMonic p q = 1` iff `p` and `q` are coprime. -/
theorem gcdMonic_eq_one_iff (p q : Poly F) :
    CPolynomial.gcdMonic p q = 1 ↔ IsCoprime (CPolynomial.toPoly p) (CPolynomial.toPoly q) := by
  rw [← EuclideanDomain.gcd_isUnit_iff]
  constructor
  · intro h
    have := CPolynomial.gcdMonic_toPoly_eq_normalize_gcd p q
    rw [h, CPolynomial.toPoly_one] at this
    exact (normalize_eq_one.1 this.symm)
  · intro h
    apply CPolynomial.toPoly_injective
    rw [CPolynomial.gcdMonic_toPoly_eq_normalize_gcd, CPolynomial.toPoly_one]
    exact normalize_eq_one.2 h

end Gcd

/-- `zig` is onto. -/
theorem zig_surj (z : ℤ) : ∃ n, zig n = z := by
  rcases le_or_gt 0 z with h | h
  · refine ⟨2 * z.toNat, ?_⟩
    unfold zig
    rw [if_pos (by omega)]
    omega
  · refine ⟨2 * (-z).toNat - 1, ?_⟩
    unfold zig
    rw [if_neg (by omega)]
    omega

/-- **R-S5a. `pt` is onto.** -/
theorem pt_surj : (m : ℕ) → (a : Fin m → ℤ) → ∃ j, pt m j = a
  | 0, a => ⟨0, funext fun i => i.elim0⟩
  | m + 1, a => by
    obtain ⟨u, hu⟩ := zig_surj (a 0)
    obtain ⟨v, hv⟩ := pt_surj m (Fin.tail a)
    refine ⟨Nat.pair u v, ?_⟩
    rw [pt, Nat.unpair_pair, hu, hv]
    exact Fin.cons_self_tail a

section FQ
variable {k : ℕ}

/-- The cleared polynomial has `S`'s degree. -/
theorem natDegree_polyZ (S : Poly (FQ k)) (ps : List (FQpair k)) (hps : repsOfSpec S ps) :
    (polyZ ps).natDegree = S.natDegree := by
  have h := congrArg Polynomial.natDegree (polyZ_map_frac S ps hps)
  rw [Polynomial.natDegree_map_eq_of_injective (IsFractionRing.injective _ _),
    Polynomial.natDegree_C_mul (Δ_ne_zero ps),
    Polynomial.natDegree_map_eq_of_injective toFracHom.injective,
    ← CPolynomial.natDegree_toPoly] at h
  exact h

theorem polyZ_ne_zero (S : Poly (FQ k)) (ps : List (FQpair k)) (hps : repsOfSpec S ps)
    (hS : S ≠ 0) : polyZ ps ≠ 0 := by
  intro h
  have := polyZ_map_frac S ps hps
  rw [h, Polynomial.map_zero, eq_comm, mul_eq_zero, Polynomial.C_eq_zero,
    Polynomial.map_eq_zero_iff toFracHom.injective] at this
  rcases this with h1 | h1
  · exact Δ_ne_zero ps h1
  · exact toPoly_ne_zero' hS h1

/-- **The resultant of the cleared polynomial and its derivative is nonzero** when `S` is coprime
to `S′`. -/
theorem resultant_polyZ_ne_zero (S : Poly (FQ k)) (ps : List (FQpair k)) (hps : repsOfSpec S ps)
    (hc : IsCoprime (CPolynomial.toPoly S) (Polynomial.derivative (CPolynomial.toPoly S))) :
    (polyZ ps).resultant (Polynomial.derivative (polyZ ps)) ≠ 0 := by
  intro h0
  set φ := algebraMap (MvPolynomial (Fin (k + 1)) ℤ) (FQpair.Fk k) with hφ
  have hinj : Function.Injective φ := IsFractionRing.injective _ _
  set P := polyZ ps
  have hm : (P.map φ).resultant ((Polynomial.derivative P).map φ) = 0 := by
    rw [show (P.map φ).resultant ((Polynomial.derivative P).map φ) =
        (P.map φ).resultant ((Polynomial.derivative P).map φ) P.natDegree
          (Polynomial.derivative P).natDegree by
      rw [Polynomial.natDegree_map_eq_of_injective hinj,
        Polynomial.natDegree_map_eq_of_injective hinj],
      Polynomial.resultant_map_map, h0, map_zero]
  rw [← Polynomial.derivative_map, polyZ_map_frac S ps hps, Polynomial.derivative_C_mul] at hm
  have hcF : IsCoprime (Polynomial.C (Δ ps) * (CPolynomial.toPoly S).map toFracHom)
      (Polynomial.C (Δ ps) * Polynomial.derivative ((CPolynomial.toPoly S).map toFracHom)) := by
    rw [isCoprime_mul_unit_left (Polynomial.isUnit_C.2 (isUnit_iff_ne_zero.2 (Δ_ne_zero ps))),
      Polynomial.derivative_map]
    exact hc.map (Polynomial.mapRingHom toFracHom)
  exact (Polynomial.resultant_eq_zero_iff.1 hm).2 hcF

/-- **A point where `lc(P)·Res(P, P′)` does not vanish is lucky.** -/
theorem luckyB_of_eval (S : Poly (FQ k)) (ps : List (FQpair k)) (hps : repsOfSpec S ps)
    (a : Fin (k + 1) → ℤ) (hlc : MvPolynomial.eval a (polyZ ps).leadingCoeff ≠ 0)
    (hr : MvPolynomial.eval a ((polyZ ps).resultant (Polynomial.derivative (polyZ ps))) ≠ 0) :
    luckyB (clearQ ps) a = true := by
  set P := polyZ ps
  set ψ : MvPolynomial (Fin (k + 1)) ℤ →+* ℚ := (Int.castRingHom ℚ).comp (MvPolynomial.eval a)
  have hψ : ∀ x, ψ x = 0 ↔ MvPolynomial.eval a x = 0 := fun x => by simp [ψ]
  have hQ : CPolynomial.toPoly (specQ (clearQ ps) a) = P.map ψ := by
    rw [toPoly_specQ_clearQ, Polynomial.map_map]
  have hlcψ : ψ P.leadingCoeff ≠ 0 := fun h => hlc ((hψ _).1 h)
  have hdeg : (P.map ψ).natDegree = P.natDegree :=
    Polynomial.natDegree_map_of_leadingCoeff_ne_zero ψ hlcψ
  have hQ0 : P.map ψ ≠ 0 := by
    intro h; apply hlcψ
    rw [← Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero ψ hlcψ, h, Polynomial.leadingCoeff_zero]
  have hdeg' : (Polynomial.derivative (P.map ψ)).natDegree = (Polynomial.derivative P).natDegree := by
    rw [Polynomial.natDegree_derivative, Polynomial.natDegree_derivative, hdeg]
  have hres : (P.map ψ).resultant (Polynomial.derivative (P.map ψ)) ≠ 0 := by
    rw [show (P.map ψ).resultant (Polynomial.derivative (P.map ψ)) =
        (P.map ψ).resultant ((Polynomial.derivative P).map ψ) P.natDegree
          (Polynomial.derivative P).natDegree by
      rw [← hdeg, ← hdeg', Polynomial.derivative_map],
      Polynomial.resultant_map_map]
    exact fun h => hr ((hψ _).1 h)
  have hcop : IsCoprime (P.map ψ) (Polynomial.derivative (P.map ψ)) := by
    by_contra hn
    exact hres (Polynomial.resultant_eq_zero_iff.2 ⟨Or.inl hQ0, hn⟩)
  have hlen : (clearQ ps).length = P.natDegree + 1 := by
    rw [length_clearQ, natDegree_polyZ S ps hps, hps.1]
  unfold luckyB
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [hlen, CPolynomial.natDegree_toPoly, hQ, hdeg]
  · rw [CPolynomial.leadingCoeff_toPoly, hQ]
    exact Polynomial.leadingCoeff_ne_zero.2 hQ0
  · rw [gcdMonic_eq_one_iff, CPolynomial.derivative_toPoly, hQ]
    exact hcop

/-- **R-S5. A lucky point exists** when `GoodB` holds: `S ≠ 0` squarefree (`gcd(S, S′) = 1`) and
`ps` represent it. Through the resultant: `lc(P)·Res(P, P′) ≠ 0` in `ℤ[c]`, so it does not vanish
at some integer point (`MvPolynomial.funext`), which `pt` reaches (`pt_surj`). -/
theorem exists_lucky (S : Poly (FQ k)) (ps : List (FQpair k)) (h : GoodB S ps) :
    ∃ j, luckyB (clearQ ps) (pt (k + 1) j) = true := by
  obtain ⟨hS, hg, hlen, hrep⟩ := h
  have hps : repsOfSpec S ps := ⟨hlen, hrep⟩
  have hc := (gcdMonic_eq_one_iff S _).1 hg
  rw [CPolynomial.derivative_toPoly] at hc
  set P := polyZ ps
  have hne : P.leadingCoeff * P.resultant (Polynomial.derivative P) ≠ 0 :=
    mul_ne_zero (Polynomial.leadingCoeff_ne_zero.2 (polyZ_ne_zero S ps hps hS))
      (resultant_polyZ_ne_zero S ps hps hc)
  obtain ⟨a, ha⟩ : ∃ a : Fin (k + 1) → ℤ,
      MvPolynomial.eval a (P.leadingCoeff * P.resultant (Polynomial.derivative P)) ≠ 0 := by
    by_contra hall
    simp only [not_exists, not_not] at hall
    exact hne (MvPolynomial.funext fun x => by rw [hall x, map_zero])
  rw [map_mul] at ha
  obtain ⟨j, rfl⟩ := pt_surj (k + 1) a
  exact ⟨j, luckyB_of_eval S ps hps _ (left_ne_zero_of_mul ha) (right_ne_zero_of_mul ha)⟩

end FQ

end Risch.Roots
