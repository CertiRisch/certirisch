import Risch.AlgC.Spec

/-!
# ADR 0052 B: irreducibility and factorization services over a computable field `K`

B-D1–B-D3 and B-S3, verbatim from ADR 0052 Appendix A (draft v3; signed off 2026-11-21). The
interface principle (decision 5): Risch code depends only on these interfaces; implementations
(F1's `irrCertSystemQ`, `factorSystemQ` in `Risch.Fac.Instances`) are instances.
-/

namespace Risch.AlgC

open CompPoly Risch.GC Risch.NumField

/-! ## B. Irreducibility and factorization over a computable field `K` -/

/-- **B-D1. A certificate system** for irreducibility of monic polynomials over `K`: a checker
on witnesses, sound, and a computable producer that is complete (its witness passes for every
monic irreducible polynomial; review M-4), so `check g (produce g)` decides irreducibility of a
monic `g`. The `K`-generic curve stack's `checkPlace`/`checkFibre`/`checkIrr` take one (today's
ℚ checks `checkIrrQZ` are its ℚ fast path). -/
structure IrrCertSystem (K : Type) [Field K] [BEq K] [LawfulBEq K] (W : Type) where
  check : Poly K → W → Bool
  produce : Poly K → W
  sound : ∀ g w, check g w = true → Irreducible (CPolynomial.toPoly g)
  complete : ∀ g : Poly K, g.leadingCoeff = 1 → Irreducible (CPolynomial.toPoly g) →
    check g (produce g) = true

/-- **B-D2. A factorization system over `K`** (what F2 must supply; review M-4): every nonzero
`g` is `lc(g) · Π qᵉ` with the `q` monic irreducible and pairwise distinct, every `e ≥ 1`. Places
and fibres need the factors, not only certificates for given ones. -/
structure FactorSystem (K : Type) [Field K] [BEq K] [LawfulBEq K] where
  factor : Poly K → List (Poly K × ℕ)
  spec : ∀ g : Poly K, g ≠ 0 →
    CPolynomial.C g.leadingCoeff * ((factor g).map fun qe => qe.1 ^ qe.2).prod = g ∧
      ((factor g).map (·.1)).Nodup ∧
      ∀ qe ∈ factor g, qe.1.leadingCoeff = 1 ∧ Irreducible (CPolynomial.toPoly qe.1) ∧ 1 ≤ qe.2

/-- **B-S3's construction (an irreducibility service from a factorization service; re-review
M-2, informational).** A computable `IrrCertSystem K Unit` from any `FactorSystem K`: `g` passes iff it
is nonzero and its own factorization is `[(g, 1)]`. So F2's one hard obligation is
`FactorSystem`; certificate systems with real witnesses are for checked accelerators. -/
def FactorSystem.toIrrCert {K : Type} [Field K] [BEq K] [LawfulBEq K] [DecidableEq (Poly K)]
    (F : FactorSystem K) : IrrCertSystem K Unit where
  check g _ := decide (g ≠ 0 ∧ F.factor g = [(g, 1)])
  produce _ := ()
  sound g _ h := by
    obtain ⟨hg, hf⟩ := of_decide_eq_true h
    have := ((F.spec g hg).2.2 (g, 1) (by rw [hf]; exact List.mem_singleton_self _)).2.1
    exact this
  complete g hlc hi := by
    have hg : g ≠ 0 := by
      rintro rfl; simp [CPolynomial.toPoly_zero] at hi
    refine decide_eq_true ⟨hg, ?_⟩
    obtain ⟨hprod, -, hfac⟩ := F.spec g hg
    have hp := congrArg CPolynomial.toPoly hprod
    rw [CPolynomial.toPoly_mul, CPolynomial.C_toPoly, hlc, Polynomial.C_1, one_mul] at hp
    have hprodT : ∀ l : List (Poly K × ℕ),
        CPolynomial.toPoly ((l.map fun qe => qe.1 ^ qe.2).prod) =
          (l.map fun qe => CPolynomial.toPoly qe.1 ^ qe.2).prod := by
      intro l; induction l with
      | nil => simp [CPolynomial.toPoly_one]
      | cons a l ih => simp [CPolynomial.toPoly_mul, CPolynomial.toPoly_pow, ih]
    rw [hprodT] at hp
    have hnu : ∀ qe ∈ F.factor g, ¬ IsUnit (CPolynomial.toPoly qe.1 ^ qe.2) := fun qe hq hu' =>
      (hfac qe hq).2.1.not_isUnit ((isUnit_pow_iff (by have := (hfac qe hq).2.2; omega)).1 hu')
    have hi' : Irreducible (((F.factor g).map fun qe => CPolynomial.toPoly qe.1 ^ qe.2).prod) := by
      rwa [← hp] at hi
    match hl : F.factor g, hi', hnu, hfac, hp with
    | [], hi', _, _, _ => exact absurd hi' (by simp)
    | (q, e) :: rest, hi', hnu, hfac, hp =>
      have hrest : rest = [] := by
        rcases rest with _ | ⟨qe', rest'⟩
        · rfl
        · rw [List.map_cons, List.prod_cons] at hi'
          rcases hi'.isUnit_or_isUnit rfl with h1 | h1
          · exact absurd h1 (hnu _ (List.mem_cons_self ..))
          · rw [List.map_cons, List.prod_cons] at h1
            exact absurd (isUnit_of_mul_isUnit_left h1)
              (hnu _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
      subst hrest
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at hi' hp
      have he : e = 1 := by
        obtain ⟨-, hq, he1⟩ := hfac (q, e) (List.mem_cons_self ..)
        rcases Nat.exists_eq_add_of_le he1 with ⟨k, rfl⟩
        rcases k with _ | k
        · rfl
        · rw [show 1 + (k + 1) = (k + 1) + 1 by omega, pow_succ] at hi'
          rcases hi'.isUnit_or_isUnit rfl with h1 | h1
          · exact absurd ((isUnit_pow_iff (by omega)).1 h1) hq.not_isUnit
          · exact absurd h1 hq.not_isUnit
      subst he
      have hq : q = g := CPolynomial.toPoly_injective (by rw [← hp, pow_one])
      rw [hq]

/-- **B-S3.** Every factorization system gives an irreducibility certificate system (proved:
`FactorSystem.toIrrCert`, sound by `spec`, complete by unique factorization of a monic irreducible
`g`), whose check is "`g ≠ 0` and `factor g = [(g, 1)]`". -/
theorem irrCert_of_factorSystem {K : Type} [Field K] [BEq K] [LawfulBEq K] [DecidableEq (Poly K)]
    (F : FactorSystem K) :
    ∃ S : IrrCertSystem K Unit, ∀ g w, S.check g w = decide (g ≠ 0 ∧ F.factor g = [(g, 1)]) :=
  ⟨F.toIrrCert, fun _ _ => rfl⟩

/-- **B-D3. F2's obligation, stated now (re-review M-2).** Constant fields come from the runs'
`μ`, so F2 delivers a **family**: for every number field `NF P` it is handed (its `Field`
instance from `Fact (Irreducible P.poly)`, which a passing `checkIrrZ` gives:
`fact_irreducible_of_checkIrrZ`), a factorization system over it, as one computable `def` of this
type, `#guard`ed through the interface on real inputs (rule R2). Its irreducibility service then
follows by B-S3 (`IrrCertDeliverable`). -/
abbrev FactorDeliverable : Type :=
  (P : CompPoly.Extension.ExtensionParams ℚ) → [Fact (Irreducible P.poly)] → FactorSystem (NF P)

/-- **B-D3.** The irreducibility half of F2's obligation (met from `FactorDeliverable` by B-S3,
or directly by a checked accelerator with its own witnesses). -/
abbrev IrrCertDeliverable (W : CompPoly.Extension.ExtensionParams ℚ → Type) : Type :=
  (P : CompPoly.Extension.ExtensionParams ℚ) → [Fact (Irreducible P.poly)] → IrrCertSystem (NF P) (W P)

-- B-S1 and B-S2 (ℚ's systems, from F1's producer and factorization) are stated after F1's
-- definitions, at the end of part C, where F1's `irrCertSystemQ` and `factorSystemQ` are the first
-- instances of these interfaces (the interface principle: the Risch code depends only on
-- interfaces stating a service's contract, correctness and completeness; implementations are
-- instances, so another verified implementation or a checked accelerator can be swapped in).

end Risch.AlgC
