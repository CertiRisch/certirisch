import Risch.AlgC.M4.P7.CenterP
import Risch.AlgC.M4.P6.SuppFactsP
import Risch.AlgC.M4.P7.WitKP

/-!
# ADR 0062 P7 (D, for P7-S5): helpers for the finite places

- `root_factorQ`: a root of `V` in `Ck` is a root of a listed factor of `V`;
- `fibreP_π`: `supportP`'s fibre over `π` has `π` as its `π`;
- `listed_P`: a place containing `π(x)` is listed in `supportP`'s fibre over `π` (fibre completeness);
- `phi_poly_x`: `φ(π(x))` has order `≥ 0` and constant coefficient `π(α)`.
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M4.P7

open Polynomial CompPoly Risch.GC Risch.GCInt IsDedekindDomain Risch.AlgC Risch.AlgC.M1 Risch.AlgC.M4 Risch.AlgC.M4.P6

local notation "tp" => CompPoly.CPolynomial.toPoly

variable {W : Type} [Inhabited W]

/-- A root of `V ≠ 0` is a root of one of `factorQ V`'s factors. -/
lemma root_factorQ {Ck : Type} [Field Ck] [CharZero Ck] (V : PQ) (hV : V ≠ 0) (α : Ck)
    (h : ((tp V).map (algebraMap ℚ Ck)).eval α = 0) :
    ∃ π ∈ (factorQ V).map (·.1), ((tp π).map (algebraMap ℚ Ck)).eval α = 0 := by
  classical
  obtain ⟨hexp, -, -⟩ := factorQ_spec V hV
  rw [← hexp, expandF, CPolynomial.toPoly_mul, Polynomial.map_mul, eval_mul, CPolynomial.C_toPoly, map_C,
    eval_C] at h
  have hlc : algebraMap ℚ Ck V.leadingCoeff ≠ 0 := by
    rw [ne_eq, map_eq_zero_iff _ (algebraMap ℚ Ck).injective]
    exact fun h0 => hV (by
      have := CPolynomial.leadingCoeff_toPoly V
      rw [h0] at this
      exact CPolynomial.toPoly_injective (by rw [CPolynomial.toPoly_zero]; exact leadingCoeff_eq_zero.1 this.symm))
  have h2 := (mul_eq_zero.1 h).resolve_left hlc
  rw [← CPolynomial.ringEquiv_apply, map_list_prod, Polynomial.map_list_prod, eval_list_prod,
    List.prod_eq_zero_iff] at h2
  obtain ⟨c, hc, hc0⟩ := List.mem_map.1 h2
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hc
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hq
  obtain ⟨πe, hπe, rfl⟩ := List.mem_map.1 hr
  refine ⟨πe.1, List.mem_map.2 ⟨πe, hπe, rfl⟩, ?_⟩
  rw [CPolynomial.ringEquiv_apply, CPolynomial.toPoly_pow, Polynomial.map_pow, eval_pow] at hc0
  exact pow_eq_zero_iff'.1 hc0 |>.1

lemma fibreP_π (F : FactorDeliverable) (S : IrrCertSystem ℚ W) (C : Curve ℚ) (π : PQ) (N : ℕ) :
    (fibreP F S C π N).π = π := by
  unfold fibreP fibreQP fibreNFP
  split_ifs <;> rfl

/-- **A place containing `π(x)` is listed** in `supportP`'s fibre over `π`. -/
lemma listed_P (F : FactorDeliverable) (S : IrrCertSystem ℚ W) (inp : AlgInput) [Fact (Irreducible inp.C.toPolyK)]
    (hC : ClassP inp.C) (N : ℕ) (i : ℕ) (hi : i < (supportP F S inp N).fins.length)
    (v : HeightOneSpectrum (OC inp.C))
    (hv : algebraMap ℚ[X] (OC inp.C) (tp ((supportP F S inp N).fins[i]).π) ∈ v.asIdeal) :
    ∃ j, ∃ hj : j < ((supportP F S inp N).fins[i]).places.length,
      Risch.GC.K.PlaceIs inp.C ((supportP F S inp N).fins[i]).places[j] v.asIdeal := by
  obtain ⟨hCs, hsq, hsm⟩ := hC
  have hsF := suppFacts_supportP F S inp hCs hsq hsm N
  have hn : 1 ≤ inp.C.n := by have := hCs.1; omega
  have hmem : (supportP F S inp N).fins[i] ∈ (supportP F S inp N).fins := List.getElem_mem hi
  have hfw := hsF.fibs _ hmem
  obtain ⟨-, hπirr⟩ := Risch.AlgC.M2.pi_monic_irrK inp.C hn _ hsF _ hmem
  obtain ⟨P, -, hP, -, hall⟩ := Risch.GC.K.fibre_complete_of_basis _ _ hsF.fin _ hfw
  have hmax : (Ideal.span {tp ((supportP F S inp N).fins[i]).π} : Ideal ℚ[X]).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible hπirr
  have hle : (Ideal.span {tp ((supportP F S inp N).fins[i]).π} : Ideal ℚ[X]) ≤ v.asIdeal.under ℚ[X] := by
    rw [Ideal.span_le, Set.singleton_subset_iff]; exact hv
  have hne : v.asIdeal.under ℚ[X] ≠ ⊤ := (Ideal.IsPrime.under ℚ[X] v.asIdeal).ne_top
  have hlies : v.asIdeal.LiesOver (Ideal.span {tp ((supportP F S inp N).fins[i]).π}) :=
    ⟨hmax.eq_of_le hne hle⟩
  obtain ⟨j, hj⟩ := hall v.asIdeal v.isPrime hlies
  obtain ⟨ε, hε, hval⟩ := hP j
  exact ⟨j, j.2, ε, hε, hj ▸ hval⟩

section Phi

variable {inp : AlgInput} [Fact (Irreducible inp.C.toPolyK)] {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck]
  [Field L] [Differential L] [Algebra Ck L] [CharZero L]

/-- `φ(q(x))`: order `≥ 0` and constant coefficient `q(α)`. -/
lemma phi_poly_x (R : AlgReal inp Ck L) (p : DPlace Ck L) (hx : (0 : WithTop ℤ) ≤ (p.φ R.x).orderTop) (q : ℚ[X]) :
    (0 : WithTop ℤ) ≤ (p.φ (embR R (algebraMap ℚ[X] (FF inp.C) q))).orderTop ∧
      (p.φ (embR R (algebraMap ℚ[X] (FF inp.C) q))).coeff 0 = q.eval₂ (algebraMap ℚ Ck) ((p.φ R.x).coeff 0) := by
  have h : p.φ (embR R (algebraMap ℚ[X] (FF inp.C) q)) = aeval (p.φ R.x) q := by
    rw [embR_ιA, aeval_def, aeval_def, Polynomial.hom_eval₂,
      RingHom.ext_rat (p.φ.comp (algebraMap ℚ L)) (algebraMap ℚ (LaurentSeries Ck))]
  rw [h]
  exact coeff0_aevalQ hx q

end Phi

end Risch.AlgC.M4.P7
