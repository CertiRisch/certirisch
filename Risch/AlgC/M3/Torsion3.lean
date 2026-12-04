import Risch.AlgC.M3.DescMain3
import Risch.AlgC.M3.ResDivNF3Deg
import Risch.AlgC.M3.ResRational3
import Risch.AlgC.M2.RB.TorsionK

/-!
# ADR 0060 stage S3: M3-K1 `trager_span3` and `torsion_of_elementary3` (M2-S9, M2-S16 on K1)

`trager_span3` is milestone 2's proof (it reads no scope hypothesis). `torsion_of_elementary3` is milestone
2's assembly with the K1 pieces: `resDivNF_spec3`, `res_isAlgebraic3` (residues at infinity are roots of
`R∞ ≠ 0`), and `principal_descentK_core3` (several places at infinity).
-/

set_option linter.unusedSectionVars false

open Polynomial CompPoly Risch Risch.Hyp Risch.GC Risch.GCInt Risch.G5 Risch.AlgC Risch.AlgC.M1 Risch.AlgC.M2
  Risch.NumField
open scoped Differential

namespace Risch.AlgC.M3

local notation "tp" => CPolynomial.toPoly

section Res

variable {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
  [Algebra Ck L] [CharZero L]

local notation "mC" => Polynomial.map (algebraMap ℚ Ck)

include Ck in
/-- `resPoly (upper J)` is nonzero (milestone 1's `resPoly_rat_iff`, first part; read through any
algebraically closed `Ck`). -/
lemma resPoly_upper_ne_zero3 {J : AlgInput} (hS : kumSqf J.C = true) (hd : J.den ≠ 0) {T : PQ}
    (hT : superF J.C = some T) : resPoly (upper J) ≠ 0 := by
  have : Fact (Irreducible J.C.toPolyK) := ⟨irreducible_of_checkEis' _ _ (checkEis_eisOf_kum _ hS)⟩
  obtain ⟨T', hTT, hsq⟩ := squarefree_of_kumSqf hS
  have hTe : T' = T := Option.some.inj (hTT.symm.trans hT)
  rw [hTe] at hsq
  obtain ⟨hn2, -, hd2⟩ := Risch.AlgC.M2.kumSqf_shape hS hT
  have hh := checkHerm_hermOf_of hT hsq (by omega) (gOf J) hd
  obtain ⟨-, hcop⟩ := herm_sound hh
  have hrd : tp (hermOf J.C (gOf J)).r.d ≠ 0 := by
    simp only [checkHerm, Bool.and_eq_true, bne_iff_ne, ne_eq] at hh
    intro h0; exact hh.1.1.2 (CPolynomial.toPoly_injective (h0.trans CPolynomial.toPoly_zero.symm))
  have hDs : (mC (tp (hermOf J.C (gOf J)).r.d)).Separable :=
    Polynomial.Separable.map (show (tp (hermOf J.C (gOf J)).r.d).Separable from hcop)
  have hres : resPoly (upper J) = rPoly J.C.n T (hermOf J.C (gOf J)).r.d (hermOf J.C (gOf J)).r.c := by
    simp only [resPoly, show (upper J).C = J.C from rfl, hT, Risch.AlgC.M2.gOf_upper]
  have hP := toPoly_rPoly J.C.n (by omega) T (hermOf J.C (gOf J)).r.d (hermOf J.C (gOf J)).r.c
  have hmap := rMath_map (algebraMap ℚ Ck) J.C.n (by omega) (tp T) (tp (hermOf J.C (gOf J)).r.d)
    (fun k => tp (lget (hermOf J.C (gOf J)).r.c k))
  have hD' : mC (tp (hermOf J.C (gOf J)).r.d) ≠ 0 := hDs.ne_zero
  have hlc : (mC (tp (hermOf J.C (gOf J)).r.d)).leadingCoeff ^ degB J.C.n (tp T) (tp (hermOf J.C (gOf J)).r.d)
      (fun k => tp (lget (hermOf J.C (gOf J)).r.c k)) ≠ 0 := pow_ne_zero _ (leadingCoeff_ne_zero.2 hD')
  have hb : ∀ ab ∈ ptsPairs (algebraMap ℚ Ck) J.C.n (tp T) (tp (hermOf J.C (gOf J)).r.d)
      (fun k => tp (lget (hermOf J.C (gOf J)).r.c k)), ab.2 ≠ 0 := by
    intro ab hab
    simp only [ptsPairs, Multiset.mem_bind, Multiset.mem_map] at hab
    obtain ⟨α, hα, β, -, rfl⟩ := hab
    have := hDs.aeval_derivative_ne_zero (x := α) (by rw [coe_aeval_eq_eval]; exact (mem_roots hD').1 hα)
    rw [coe_aeval_eq_eval] at this
    exact neg_ne_zero.2 this
  have hne0 : Polynomial.C ((mC (tp (hermOf J.C (gOf J)).r.d)).leadingCoeff ^ degB J.C.n (tp T)
      (tp (hermOf J.C (gOf J)).r.d) (fun k => tp (lget (hermOf J.C (gOf J)).r.c k))) *
      ((ptsPairs (algebraMap ℚ Ck) J.C.n (tp T) (tp (hermOf J.C (gOf J)).r.d)
        (fun k => tp (lget (hermOf J.C (gOf J)).r.c k))).map fun ab =>
          Polynomial.C ab.1 - X * Polynomial.C ab.2).prod ≠ 0 := by
    refine mul_ne_zero (Polynomial.C_ne_zero.2 hlc) (Multiset.prod_ne_zero fun h => ?_)
    obtain ⟨ab, hab, h0⟩ := Multiset.mem_map.1 h
    have := congrArg (fun q => q.coeff 1) h0
    simp only [coeff_sub, coeff_C, coeff_X_mul, Polynomial.coeff_zero] at this
    exact hb ab hab (by simpa using this)
  have hne : resPoly (upper J) ≠ 0 := by
    intro h0; apply hne0; rw [← hmap, ← hP, ← hres, h0, CPolynomial.toPoly_zero, Polynomial.map_zero]
  exact hne


/-- **Residues are algebraic** on K1 (M3-S5: `res = e·z`, `z` a root of `resPoly ≠ 0`, of `R∞ ≠ 0`, or `0`). -/
lemma res_isAlgebraic3 {inp : AlgInput} (hS : S2K inp) (hlen : inp.num.length ≤ inp.C.n)
    (R : AlgReal inp Ck L) (p : DPlace Ck L) : IsAlgebraic ℚ (p.res (R.gVal - g0Val R)) := by
  obtain ⟨e, z, -, hez, hz⟩ := res_root3 hS.1 hS.2 hlen R p
  rw [hez]
  refine IsAlgebraic.mul ?_ ?_
  · rw [show ((e : ℕ) : Ck) = algebraMap ℚ Ck (e : ℚ) by simp]; exact isAlgebraic_algebraMap _
  · obtain ⟨T, hT, -⟩ := squarefree_of_kumSqf hS.1
    obtain ⟨hn2, -, hd2⟩ := Risch.AlgC.M2.kumSqf_shape hS.1 hT
    rcases hz with rfl | hz | hz
    · exact isAlgebraic_zero
    · have hS' : kumSqf (red inp).C = true := hS.1
      have hd' : (red inp).den ≠ 0 := hS.2
      have hne := resPoly_upper_ne_zero3 (Ck := Ck) hS' hd' hT
      refine ⟨tp (resPoly (upper (red inp))), fun h0 => hne (CPolynomial.toPoly_injective
        (h0.trans CPolynomial.toPoly_zero.symm)), ?_⟩
      rw [aeval_def]; exact hz
    · have hg1 : 1 ≤ Nat.gcd inp.C.n T.natDegree := Nat.gcd_pos_of_pos_left _ (by omega)
      haveI : NeZero ((Nat.gcd inp.C.n T.natDegree : ℕ) : Ck) :=
        ⟨by exact_mod_cast (show Nat.gcd inp.C.n T.natDegree ≠ 0 by omega)⟩
      obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot Ck (Nat.gcd inp.C.n T.natDegree)
      obtain ⟨u₀, hu₀⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap ℚ Ck T.leadingCoeff) (by omega : 0 < Nat.gcd inp.C.n T.natDegree)
      have hne := (rInf_roots (Ck := Ck) (inp := inp) hT hg1 hζ u₀ hu₀).1
      refine ⟨tp (rInf (upper (red inp))), fun h0 => hne (CPolynomial.toPoly_injective
        (h0.trans CPolynomial.toPoly_zero.symm)), ?_⟩
      rw [aeval_def]; exact hz

end Res

end Risch.AlgC.M3

section
namespace Risch.AlgC.M2
open Risch Risch.Hyp Risch.GC Risch.GCInt Risch.G5 Risch.AlgC.M1 Polynomial Laurent CompPoly
open scoped Differential Risch
open Risch.AlgC.M3
/-- **M3-K1-trager_span (`trager_span`; source: M2-S9 [v1 text; Trager for ℚ-linear functionals]).** Generated K1 text (ADR 0060 part 2). -/
theorem trager_span3 {inp : AlgInput} (hS : S2K inp) (hlen : inp.num.length ≤ inp.C.n)
    {Ck : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck]
    (L : Type) [Field L] [Differential L] [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L)
    (hel : HasElementaryIntegralAnyConstants L (R.gVal - g0Val R)) (lam : Ck →ₗ[ℚ] ℚ) :
    ∃ (m : ℕ) (u : L), 1 ≤ m ∧ u ≠ 0 ∧ ∀ p : DPlace Ck L,
      ((p.φ u).order : ℚ) = (m : ℚ) * lam (p.res (R.gVal - g0Val R)) := by
  classical
  set r := R.gVal - g0Val R with hrdef
  obtain ⟨ι, _, cc, hcc, u, v, hf⟩ := liouville_anyConstants (constantsAlgClosed_of R.const R.constants) hel
  choose γ hγ using fun i => R.constants (cc i) (hcc i)
  set u' : ι → L := fun i => if u i = 0 then 1 else u i with hu'def
  have hu' : ∀ i, u' i ≠ 0 := fun i => by
    simp only [hu'def]; split_ifs with h
    · exact one_ne_zero
    · exact h
  have hlu : ∀ i, Differential.logDeriv (u' i) = Differential.logDeriv (u i) := fun i => by
    simp only [hu'def]; split_ifs with h
    · rw [h, Differential.logDeriv_one, Differential.logDeriv_zero]
    · rfl
  have hfF : r = ∑ i, algebraMap Ck L (γ i) * Differential.logDeriv (u' i) + v′ := by
    rw [hf]; congr 1; apply Finset.sum_congr rfl; intro i _
    rw [hlu i, hγ i]
  have hres : ∀ q : DPlace Ck L, q.res r = ∑ i, γ i * (((q.φ (u' i)).order : ℤ) : Ck) := fun q => by
    rw [hfF, DPlace.res_add, DPlace.res_deriv, add_zero, DPlace.res_sum]
    apply Finset.sum_congr rfl; intro i _
    rw [DPlace.res_const_mul]
    congr 1
    show q.res ((u' i)′ / u' i) = _
    rw [q.res_logDeriv (hu' i)]
  have hlint : ∀ n : ℤ, ∀ z : Ck, lam (z * (n : Ck)) = n * lam z := fun n z => by
    rw [show (z * (n : Ck)) = (n : ℚ) • z by rw [Rat.smul_def]; push_cast; ring, map_smul, smul_eq_mul]
  obtain ⟨D, hD, hn⟩ := exists_common_den Finset.univ fun i => lam (γ i)
  choose nn hnn using fun i => hn i (Finset.mem_univ i)
  refine ⟨D, ∏ i, u' i ^ nn i, hD, Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (hu' i), fun p => ?_⟩
  have hord : (p.φ (∏ i, u' i ^ nn i)).order = ∑ i, nn i * (p.φ (u' i)).order := by
    rw [map_prod, order_prod' _ _ fun i _ => by rw [map_zpow₀]; exact zpow_ne_zero _ ((_root_.map_ne_zero _).2 (hu' i))]
    apply Finset.sum_congr rfl; intro i _
    rw [map_zpow₀, order_zpow' ((_root_.map_ne_zero _).2 (hu' i))]
  rw [hord, hres p, map_sum]
  push_cast
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _
  rw [hlint, mul_comm ((D : ℕ) : ℚ), mul_assoc, ← hnn i, mul_comm]
end Risch.AlgC.M2
end

section
namespace Risch.AlgC.M2
open Polynomial CompPoly Risch Risch.Hyp Risch.GC Risch.GCInt Risch.G5 Risch.AlgC Risch.AlgC.M1 Risch.NumField
open scoped Differential
open Risch.AlgC.M3
set_option quotPrecheck false in
local notation "tp" => CPolynomial.toPoly
set_option quotPrecheck false in
local notation "mC" => Polynomial.map (algebraMap ℚ Ck)
/-- **M3-K1-torsion_of_elementary (`torsion_of_elementary`; source: M2-S16 [new; H-2: the "only if" of §4.2's test, assembled]).** Generated K1 text (ADR 0060 part 2). -/
theorem torsion_of_elementary3 (F : FactorDeliverable) (inp : AlgInput) (hS : S2K inp)
    (hlen : inp.num.length ≤ inp.C.n) (i : ℕ) (hi : i < (Risch.AlgC.M3.resFactors3 inp).length)
    (h2 : 2 ≤ ((Risch.AlgC.M3.resFactors3 inp).getD i 0).natDegree)
    [Fact (Irreducible (Risch.AlgC.M3.resField3 inp i).poly)]
    [Fact (Irreducible (inp.C.baseChange (NF (Risch.AlgC.M3.resField3 inp i))).toPolyK)]
    {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
    [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L)
    (hel : HasElementaryIntegralAnyConstants L (R.gVal - g0Val R))
    (k : ℕ) (hk : k < ((Risch.AlgC.M3.resFactors3 inp).getD i 0).natDegree)
    (D : Risch.GC.K.Divisor (inp.C.baseChange (NF (Risch.AlgC.M3.resField3 inp i))))
    (hD : ⇑D = Risch.GC.K.wdivFun (inp.C.baseChange (NF (Risch.AlgC.M3.resField3 inp i)))
      (resDivNF3 F Unit inp i).2.1 ((resDivNF3 F Unit inp i).2.2.getD k default)) :
    ∃ N : ℕ, 1 ≤ N ∧ ∃ a, Risch.GC.K.PrincipalRel (inp.C.baseChange (NF (Risch.AlgC.M3.resField3 inp i))) (N • D) 0 a := by
  classical
  have : Fact (Irreducible inp.C.toPolyK) := ⟨irreducible_of_checkEis' _ _ (checkEis_eisOf_kum _ hS.1)⟩
  -- `τ`: the generator to a root `ρ` of `Rᵢ`'s modulus
  obtain ⟨ρ, hρ⟩ : ∃ ρ : Ck, aeval ρ (resField3 inp i).poly = 0 := by
    have hirr : Irreducible (resField3 inp i).poly := Fact.out
    have hdeg : ((resField3 inp i).poly.map (algebraMap ℚ Ck)).degree ≠ 0 := by
      rw [Polynomial.degree_map]; exact (Polynomial.degree_pos_of_irreducible hirr).ne'
    obtain ⟨ρ, hρ⟩ := IsAlgClosed.exists_root _ hdeg
    exact ⟨ρ, by rw [aeval_def, ← Polynomial.eval_map]; exact hρ⟩
  set τ := embAt (resField3 inp i) ρ hρ with hτ
  have hτg : τ NF.gen = ρ := embAt_gen _ ρ hρ
  -- M2-S9 at `λ = coord_k ∘ τ⁻¹ ∘ π_ρ`
  obtain ⟨m', u, hm', hu, hordu⟩ := trager_span3 hS hlen L R hel (lamK (resField3 inp i) ρ hρ k)
  -- M2-S19K
  obtain ⟨-, -, -, -, -, -, -, hk19⟩ := resDivNF_spec3 F inp hS hlen i hi h2 (F (resField3 inp i)).toIrrCert
  have hres := (hk19 k hk).2.2 Ck L R τ
  set M := (resDivNF3 F Unit inp i).1
  have hφpow : ∀ q : DPlace Ck L, (q.φ (u ^ M)).order = (M : ℤ) * (q.φ u).order := fun q => by
    rw [map_pow, HahnSeries.order_pow, nsmul_eq_mul]
  have hord' : ∀ (q : DPlace Ck L) (Q : Risch.GC.K.Place (inp.C.baseChange (NF (resField3 inp i)))) (e : ℕ),
      DOverK (NF (resField3 inp i)) R τ q Q e → (q.φ (u ^ M)).order = (e : ℤ) * (m' • D) Q := by
    intro q Q e hqQ
    obtain ⟨a, ha, hma⟩ := hres q Q e hqQ
    rw [hτg] at ha
    have hlam := lamK_spec (resField3 inp i) ρ hρ k _ (res_isAlgebraic3 hS hlen R q) a ha
    have h2 := hordu q
    rw [hlam] at h2
    rw [hφpow, Finsupp.smul_apply, nsmul_eq_mul]
    have hma' : (M : ℚ) * crdK (resField3 inp i) a k = (e : ℚ) * (D Q : ℚ) := by
      rw [congrFun hD Q]; exact hma
    have h3 : (((M : ℤ) * (q.φ u).order : ℤ) : ℚ) = (((e : ℤ) * ((m' : ℤ) * D Q) : ℤ) : ℚ) := by
      push_cast
      rw [h2]
      linear_combination (m' : ℚ) * hma'
    exact_mod_cast h3
  have hunseen' : ∀ q : DPlace Ck L, (∀ a : FF (inp.C.baseChange (NF (resField3 inp i))), a ≠ 0 →
      (q.φ (embRK (NF (resField3 inp i)) R τ a)).order = 0) → (q.φ (u ^ M)).order = 0 := by
    intro q hq
    have hq0 : ∀ a : FF inp.C, a ≠ 0 → (q.φ (embR R a)).order = 0 := fun a ha => by
      rw [← embRK_bcMap (NF (resField3 inp i)) R τ a]
      exact hq _ ((_root_.map_ne_zero _).2 ha)
    have h2 := hordu q
    rw [res_unseen₀ R q hq0, map_zero, mul_zero] at h2
    rw [hφpow, Int.cast_eq_zero.1 h2, mul_zero]
  obtain ⟨a, ha⟩ := principal_descentK_core3 hS.1 (NF (resField3 inp i)) Ck L R τ (m' • D) (u ^ M)
    (pow_ne_zero _ hu) hord' hunseen'
  exact ⟨m', hm', a, ha⟩
end Risch.AlgC.M2
end
