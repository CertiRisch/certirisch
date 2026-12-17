import Risch.GC.C6.C5b.CTab
import Risch.GC.C6.C5b.Defs
import Risch.GC.CheckMap

/-!
# ADR 0065 C6-7de-E2: a base point over a finite extension (§25.3; signed draft `a64cde01…`)

At `x₀ ∈ K`, the fibre algebra `A = TabAlg ((tab1 hA).map (eval x₀))` (C1's table at `x₀`) is a nonzero commutative
`K`-algebra of dimension `n`. A maximal ideal `𝔪` gives `K′ = A/𝔪`, finite over `K`, and `aᵢ = eᵢ mod 𝔪` is a
character of the table, i.e. passes `checkPtAK` with the certificate mapped to `K′`. (`Curve`s are monic in `y`, so
no `x₀` is excluded; probe 8.)
-/

set_option linter.unusedSectionVars false

namespace Risch.GC.C5c.OverK

open CompPoly Risch Risch.GC Polynomial Risch.GC.C5b Risch.GC.C5b.OverK

section TabBasis

variable {S : Type*} [CommRing S] {n : ℕ} (𝒯 : Table S n)

/-- The basis vector `eᵢ`. -/
def eB (i : Fin n) : TabAlg 𝒯 := TabAlg.ofCoord (Pi.single i 1)

/-- Constants `c ↦ c·1`. -/
def constTab (c : S) : TabAlg 𝒯 := TabAlg.ofCoord (fun m => if m = 𝒯.z then c else 0)

lemma coord_constTab_mul (c : S) (u : TabAlg 𝒯) (m : Fin n) :
    TabAlg.coord (constTab 𝒯 c * u) m = c * TabAlg.coord u m := by
  rw [TabAlg.coord_mul]
  simp only [constTab, TabAlg.coord_ofCoord]
  rw [Finset.sum_eq_single 𝒯.z (fun b _ hb => by simp [hb]) (fun h => absurd (Finset.mem_univ _) h)]
  simp only [if_pos rfl, 𝒯.isTab.unit, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single m (fun b _ hb => by simp [hb]) (fun h => absurd (Finset.mem_univ _) h)]
  simp

/-- `c ↦ c·1` is a ring homomorphism. -/
def constHom : S →+* TabAlg 𝒯 where
  toFun := constTab 𝒯
  map_one' := by ext m; rfl
  map_mul' c d := by
    ext m
    rw [coord_constTab_mul]
    simp only [constTab, TabAlg.coord_ofCoord]
    split_ifs <;> ring
  map_zero' := by ext m; simp [constTab]
  map_add' c d := by ext m; simp only [constTab, TabAlg.coord_ofCoord, TabAlg.coord_add]; split_ifs <;> ring

lemma ofCoord_smul (c : S) (v : Fin n → S) :
    (TabAlg.ofCoord (c • v) : TabAlg 𝒯) = constHom 𝒯 c * TabAlg.ofCoord v := by
  ext m
  change (c • v) m = TabAlg.coord (constTab 𝒯 c * TabAlg.ofCoord v) m
  rw [coord_constTab_mul]; rfl

lemma eB_z : eB 𝒯 𝒯.z = 1 := by
  ext m
  simp only [eB, TabAlg.coord_ofCoord, TabAlg.coord_one, Pi.single_apply]

lemma coord_eB_mul (i j m : Fin n) : TabAlg.coord (eB 𝒯 i * eB 𝒯 j) m = 𝒯.T i j m := by
  rw [TabAlg.coord_mul]
  simp only [eB, TabAlg.coord_ofCoord, Pi.single_apply, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single i (fun b _ hb => by simp [hb]) (fun h => absurd (Finset.mem_univ _) h),
    Finset.sum_eq_single j (fun b _ hb => by simp [hb]) (fun h => absurd (Finset.mem_univ _) h)]
  simp

lemma eB_mul (i j : Fin n) : eB 𝒯 i * eB 𝒯 j = ∑ k, constHom 𝒯 (𝒯.T i j k) * eB 𝒯 k := by
  ext m
  rw [coord_eB_mul]
  have hs : TabAlg.coord (∑ k, constHom 𝒯 (𝒯.T i j k) * eB 𝒯 k) m =
      ∑ k, TabAlg.coord (constTab 𝒯 (𝒯.T i j k) * eB 𝒯 k) m := by
    simp only [TabAlg.coord]; exact Finset.sum_apply m _ _
  rw [hs]
  simp only [coord_constTab_mul, eB, TabAlg.coord_ofCoord, Pi.single_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]; simp

lemma tab_nontrivial [Nontrivial S] : Nontrivial (TabAlg 𝒯) :=
  ⟨⟨0, 1, fun h => by
    have := congrArg (fun u => TabAlg.coord u 𝒯.z) h
    simp only [TabAlg.coord_zero, TabAlg.coord_one, ite_true] at this
    exact zero_ne_one this⟩⟩

end TabBasis

/-- **C6-7de-E2 (`exists_basePointK`).** At every `x₀ ∈ K` there is a point of the fibre over a finite extension:
`K′ = A/𝔪` for a maximal ideal `𝔪` of the fibre algebra `A` at `x₀`, `aᵢ = wᵢ mod 𝔪`. -/
theorem exists_basePointK {K : Type} [Field K] [DecidableEq K] [CharZero K]
    (C : Curve K) [Fact (Irreducible C.toPolyK)] {B Bi : OrderBasis K} {mc mci : MaxCert K} {δ : List ℤ}
    (hA : Risch.GC.AC.checkAccept C B mc Bi mci δ = true) (x₀ : K) :
    ∃ (K' : Type) (_ : Field K') (_ : DecidableEq K') (_ : CharZero K') (ι : K →+* K'),
      (letI := ι.toAlgebra; Module.Finite K K') ∧
        ∃ a : List K', checkPtAK C.n (CM.mapMC ι mc) (ι x₀) a = true := by
  classical
  set 𝒯₀ := (tab1 hA).map (Polynomial.evalRingHom x₀) with h𝒯₀
  haveI := tab_nontrivial 𝒯₀
  obtain ⟨𝔪, h𝔪⟩ := Ideal.exists_maximal (TabAlg 𝒯₀)
  letI : Field (TabAlg 𝒯₀ ⧸ 𝔪) := Ideal.Quotient.field 𝔪
  set ι : K →+* (TabAlg 𝒯₀ ⧸ 𝔪) := (Ideal.Quotient.mk 𝔪).comp (constHom 𝒯₀) with hι
  haveI : CharZero (TabAlg 𝒯₀ ⧸ 𝔪) := (RingHom.charZero_iff ι.injective).1 inferInstance
  have hn := n_pos_of_accept hA
  refine ⟨TabAlg 𝒯₀ ⧸ 𝔪, inferInstance, Classical.decEq _, inferInstance, ι, ?_, ?_⟩
  · letI := ι.toAlgebra
    let f : (Fin C.n → K) →ₗ[K] (TabAlg 𝒯₀ ⧸ 𝔪) :=
      { toFun := fun v => Ideal.Quotient.mk 𝔪 (TabAlg.ofCoord v)
        map_add' := fun v w => by rw [← map_add]; rfl
        map_smul' := fun c v => by
          rw [RingHom.id_apply, ofCoord_smul, map_mul, Algebra.smul_def]
          rfl }
    exact Module.Finite.of_surjective f fun q => by
      obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective q
      exact ⟨TabAlg.coord u, rfl⟩
  · set e : ℕ → (TabAlg 𝒯₀ ⧸ 𝔪) := fun i => if h : i < C.n then Ideal.Quotient.mk 𝔪 (eB 𝒯₀ ⟨i, h⟩) else 0
    have hget : ∀ i, ((List.range C.n).map e).getD i 0 = e i := fun i => by
      by_cases hi : i < C.n
      · rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, List.getElem_range]
      · rw [List.getD_eq_default _ _ (by simpa using hi)]; simp [e, hi]
    refine ⟨(List.range C.n).map e, ?_⟩
    simp only [checkPtAK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range, hget, List.length_map,
      List.length_range, true_and]
    refine ⟨?_, fun i hi j hj => ?_⟩
    · simp only [e, dif_pos hn]
      rw [show (⟨0, hn⟩ : Fin C.n) = 𝒯₀.z from rfl, eB_z, map_one]
    · simp only [e, dif_pos hi, dif_pos hj]
      rw [← map_mul, eB_mul, map_sum, Risch.GC.list_sum_range, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [dif_pos k.2, map_mul, CM.m3_map, CompPoly.CPolynomial.eval_toPoly, CM.toPoly_pm, Polynomial.eval_map_apply]
      rfl

end Risch.GC.C5c.OverK
