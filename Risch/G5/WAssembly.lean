import Risch.G5.WFibre2
import Risch.G5.CompleteDefs
import Risch.G5.RiemPlace
import Risch.G5.DiscRoots

/-!
# Milestone W (W5, ADR 0038 amendment G): the assembly of `WitnessExt`

Proof-internal helpers for G-S5 and `witnessExt_holds_of`: G-S5's conclusion from G-S5's
hypotheses together with G-S2 (`hS2`) and G-S4 (`hS4`) as hypotheses (W2 and W4 are proved on
another branch).

* `exists_fibrePoly`, `fibrePoly_unique`: every finite place lies over exactly one monic irreducible
  `π` (the monic generator of `v ∩ ℚ[x]`).
* `coprime_of_redA`: the `π` of a place all of whose points reduce to `Ā` (`ȳ_A ≠ 0`) is coprime to
  `f` (else `y ∈ v`, so every point over `v` has `η = 0`).
* `exists_placeList`: the places over an irreducible `π`, as a duplicate-free list.
* `checkSupp_iff`: `checkSupp` read as properties (the converse of `checkSupp_spec`, with the
  distinctness of the fibre polynomials as `List.Nodup`).
-/

namespace Risch.G5

open Polynomial Risch.GC CompPoly IsDedekindDomain Valued

section Fib

variable {C : Curve} [Fact (Irreducible C.toPolyK)]

/-- Every finite place lies over a monic irreducible `π`. -/
lemma exists_fibrePoly (v : HeightOneSpectrum (OC C)) :
    ∃ π : PQ, (CPolynomial.toPoly π).Monic ∧ Irreducible (CPolynomial.toPoly π) ∧
      v.asIdeal.LiesOver (Ideal.span {CPolynomial.toPoly π}) := by
  classical
  set q : Ideal ℚ[X] := Ideal.under ℚ[X] v.asIdeal with hqdef
  obtain ⟨x, hxv, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot v.ne_bot
  have hq : q ≠ ⊥ :=
    Ideal.under_ne_bot_of_integral_mem hx0 hxv (Algebra.IsIntegral.isIntegral x)
  have : q.IsPrime := Ideal.IsPrime.under ℚ[X] v.asIdeal
  set g := Submodule.IsPrincipal.generator q
  have hg : Prime g := Submodule.IsPrincipal.prime_generator_of_isPrime q hq
  have hm : (normalize g).Monic := monic_normalize hg.ne_zero
  have hmi : Irreducible (normalize g) := (associated_normalize g).irreducible hg.irreducible
  obtain ⟨π, hπ⟩ := (CPolynomial.ringEquiv (R := ℚ)).surjective (normalize g)
  rw [CPolynomial.ringEquiv_apply] at hπ
  refine ⟨π, hπ ▸ hm, hπ ▸ hmi, (Ideal.liesOver_iff _ _).2 ?_⟩
  rw [hπ, Ideal.span_singleton_eq_span_singleton.2 (associated_normalize g).symm]
  exact Submodule.IsPrincipal.span_singleton_generator q

omit [Fact (Irreducible C.toPolyK)] in
/-- A place lies over at most one monic `π`. -/
lemma fibrePoly_unique {v : HeightOneSpectrum (OC C)} {π π' : PQ}
    (hm : (CPolynomial.toPoly π).Monic) (hm' : (CPolynomial.toPoly π').Monic)
    (h : v.asIdeal.LiesOver (Ideal.span {CPolynomial.toPoly π}))
    (h' : v.asIdeal.LiesOver (Ideal.span {CPolynomial.toPoly π'})) : π = π' := by
  have e := ((Ideal.liesOver_iff _ _).1 h).trans ((Ideal.liesOver_iff _ _).1 h').symm
  exact CPolynomial.toPoly_injective
    (eq_of_monic_of_associated hm hm' (Ideal.span_singleton_eq_span_singleton.1 e))

/-- The places over an irreducible `π`, each once. -/
lemma exists_placeList {π : PQ} (hπ : Irreducible (CPolynomial.toPoly π)) :
    ∃ L : List (HeightOneSpectrum (OC C)), L.Nodup ∧
      ∀ v, v ∈ L ↔ v.asIdeal.LiesOver (Ideal.span {CPolynomial.toPoly π}) := by
  classical
  have : (Ideal.span {CPolynomial.toPoly π}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible hπ
  set S : Set (HeightOneSpectrum (OC C)) :=
    {v | v.asIdeal.LiesOver (Ideal.span {CPolynomial.toPoly π})}
  let φ : S → (Ideal.span {CPolynomial.toPoly π}).primesOver (OC C) := fun v =>
    ⟨v.1.asIdeal, v.1.isPrime, v.2⟩
  have hφ : Function.Injective φ := fun a b hab =>
    Subtype.ext (HeightOneSpectrum.ext (congrArg Subtype.val hab))
  have : Finite S := Finite.of_injective φ hφ
  have hS : S.Finite := Set.toFinite S
  exact ⟨hS.toFinset.toList, Finset.nodup_toList _, fun v => by simp [S]⟩

end Fib

section Coprime

variable {p : ℕ} [Fact p.Prime]

local notation "𝕂" => PadicAlgCl p

variable (C : Curve) [Fact (Irreducible C.toPolyK)] {f : PQ} (hf : superF C = some f)
  (gw : GoodW) (hgw : gw.s * f + gw.t * CompPoly.CPolynomial.derivative f = 1)

include hf gw hgw in
/-- **The fibre polynomial of a place reducing into `Ā` is coprime to `f`**: else `f(x) ∈ v`, so
`y ∈ v`, and a point over `v` (`exists_overPl`) has `η = 0`, reducing to `(x̄, 0) ≠ Ā` as `y_A` is a
`p`-unit. -/
lemma coprime_of_redA {xA yA : ℚ} (hyA : pUnit p yA = true) (v : HeightOneSpectrum (OC C))
    (hV : ∀ P, OverPl (p := p) C f (.inl v) P → redPt P = ptBar (p := p) xA yA) {π : PQ}
    (hπ : Irreducible (CPolynomial.toPoly π))
    (hL : v.asIdeal.LiesOver (Ideal.span {CPolynomial.toPoly π})) :
    IsCoprime (CPolynomial.toPoly π) (CPolynomial.toPoly f) := by
  rw [hπ.coprime_iff_not_dvd]
  intro hd
  have hn : 2 ≤ C.n := two_le_n_of_superF hf
  obtain ⟨P, hP⟩ := exists_overPl (p := p) C hf gw hgw (.inl v)
  rcases P with _ | ⟨ξ, η⟩
  · exact hP.elim
  have hfv : algebraMap ℚ[X] (OC C) (CPolynomial.toPoly f) ∈ v.asIdeal := by
    have : CPolynomial.toPoly f ∈ Ideal.under ℚ[X] v.asIdeal := by
      rw [← hL.over]; exact Ideal.mem_span_singleton.2 hd
    exact this
  let yO : OC C := ⟨yF C, isIntegral_yF C⟩
  have hy : yO ^ C.n = algebraMap ℚ[X] (OC C) (CPolynomial.toPoly f) := by
    apply Subtype.ext
    rw [SubmonoidClass.coe_pow]
    exact yF_pow_n C hf
  have hyv : yO ∈ v.asIdeal := v.isPrime.mem_of_pow_mem _ (hy ▸ hfv)
  have hη : η = 0 := by
    have h := hP.2 (yF C) (yB C.n) (inR_y C hn) (by
      show v.valuation (FF C) (algebraMap (OC C) (FF C) yO) < 1
      rw [HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.intValuation_lt_one_iff_mem]
      exact hyv)
    have h' : evK (p := p) (yB C.n) ξ η = 0 := h
    rwa [evK_yB hn] at h'
  have hred := hV _ hP
  subst hη
  have h1 := norm_eq_one_of_pUnit (p := p) yA hyA
  simp only [redPt, ptBar] at hred
  split_ifs at hred with hξ
  · simp only [Option.some.injEq, Prod.mk.injEq] at hred
    have h2 : Risch.JacK.rd (algebraMap ℚ 𝕂 yA) = 0 := by rw [← hred.2, rd_zero]
    rw [Risch.JacK.rd_eq_zero_iff h1.le, h1] at h2
    exact lt_irrefl _ h2

end Coprime

section Supp

/-- **`checkSupp` read as properties** (`checkSupp_spec` and its converse; the distinct fibre
polynomials as `List.Nodup`). -/
lemma checkSupp_iff (C : Curve) (B : OrderBasis) (mc : MaxCert) (Bi : OrderBasis) (mci : MaxCert)
    (s : WSupp) :
    checkSupp C B mc Bi mci s = true ↔
      checkMax C B mc = true ∧ checkMaxAt C.atInf Bi mci = true ∧
      (∀ fw ∈ s.fins, checkFibre C B fw = true) ∧ checkFibre C.atInf Bi s.inf = true ∧
      s.inf.π = pX ∧ (s.fins.map (·.π)).Nodup := by
  have hnd : (s.fins.map (·.π)).Nodup ↔ ∀ i < (s.fins.map (·.π)).length,
      ∀ j < (s.fins.map (·.π)).length, i = j ∨ lget (s.fins.map (·.π)) i ≠ lget (s.fins.map (·.π)) j := by
    constructor
    · intro h i hi j hj
      by_cases hij : i = j
      · exact Or.inl hij
      · right
        simp only [lget, List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj]
        exact fun e => hij ((h.getElem_inj_iff).1 e)
    · intro h
      rw [List.nodup_iff_injective_get]
      intro a b hab
      rcases h a a.2 b b.2 with e | e
      · exact Fin.ext e
      · exfalso; apply e
        simp only [lget, List.getD_eq_getElem _ _ a.2, List.getD_eq_getElem _ _ b.2]
        simpa using hab
  simp only [checkSupp, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq,
    Bool.or_eq_true, bne_iff_ne, ne_eq, hnd, and_assoc]

end Supp

end Risch.G5
